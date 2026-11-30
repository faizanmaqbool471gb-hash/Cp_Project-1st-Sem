// ============================================================
// PHISHNET
// Intelligent Phishing URL Detection & Risk Analysis System
// Single-file C++17 implementation for Visual Studio
// ============================================================

#include <iostream>
#include <string>
#include <vector>
#include <fstream>
#include <iomanip>
#include <algorithm>
#include <cctype>
#include <sstream>

using namespace std;

// ------------------------- STRUCTURES -------------------------

struct UrlInfo {
    string originalUrl;
    string normalizedUrl;
    string scheme;
    string host;
    string path;
    bool valid = false;
    string error;
};

struct WarningItem {
    string message;
    int points;
};

struct AnalysisResult {
    string submittedUrl;
    string host;
    bool validUrl = false;
    bool exactTrustedMatch = false;
    string similarTrustedDomain;
    int riskScore = 0;
    string riskCategory;
    string explanation;
    vector<WarningItem> warnings;
};

// ---------------------- GLOBAL CONSTANTS ----------------------

const string HISTORY_FILE = "phishnet_history.txt";
const string REPORT_FILE = "phishnet_latest_report.txt";

const string TRUSTED_DOMAINS[] = {
    "google.com",
    "youtube.com",
    "microsoft.com",
    "apple.com",
    "paypal.com",
    "amazon.com",
    "facebook.com",
    "instagram.com",
    "wikipedia.org",
    "github.com",
    "comsats.edu.pk"
};

const int TRUSTED_DOMAIN_COUNT =
    sizeof(TRUSTED_DOMAINS) / sizeof(TRUSTED_DOMAINS[0]);

// ---------------------- UTILITY FUNCTIONS ----------------------

string toLowerCopy(const string& value) {
    string result = value;

    for (size_t i = 0; i < result.size(); i++) {
        result[i] = static_cast<char>(
            tolower(static_cast<unsigned char>(result[i]))
        );
    }

    return result;
}

string trimCopy(const string& value) {
    const string whitespace = " \t\n\r";
    size_t first = value.find_first_not_of(whitespace);

    if (first == string::npos)
        return "";

    size_t last = value.find_last_not_of(whitespace);
    return value.substr(first, last - first + 1);
}

// ------------------------- URL PARSER -------------------------

UrlInfo parseUrl(const string& input) {
    UrlInfo info;
    info.originalUrl = trimCopy(input);
    info.normalizedUrl = info.originalUrl;

    if (info.originalUrl.empty()) {
        info.error = "The URL is empty.";
        return info;
    }

    for (char c : info.originalUrl) {
        if (isspace(static_cast<unsigned char>(c))) {
            info.error = "The URL contains whitespace.";
            return info;
        }
    }

    string working = info.originalUrl;
    size_t schemeEnd = working.find("://");

    // If the user omits a scheme, assume HTTPS for parsing.
    if (schemeEnd == string::npos) {
        working = "https://" + working;
        info.normalizedUrl = working;
        schemeEnd = working.find("://");
    }

    info.scheme = toLowerCopy(working.substr(0, schemeEnd));

    if (info.scheme != "http" && info.scheme != "https") {
        info.error = "Only HTTP and HTTPS URLs are supported.";
        return info;
    }

    size_t authorityStart = schemeEnd + 3;
    size_t authorityEnd = working.find_first_of("/?#", authorityStart);

    string authority = working.substr(
        authorityStart,
        authorityEnd == string::npos
            ? string::npos
            : authorityEnd - authorityStart
    );

    if (authority.empty()) {
        info.error = "No hostname was found.";
        return info;
    }

    // User information can appear before @. The host follows the final @.
    size_t atPosition = authority.rfind('@');

    if (atPosition != string::npos)
        authority = authority.substr(atPosition + 1);

    // Remove a port number from a regular hostname.
    if (!authority.empty() && authority[0] == '[') {
        size_t closingBracket = authority.find(']');

        if (closingBracket == string::npos) {
            info.error = "Malformed bracketed IP address.";
            return info;
        }

        info.host = authority.substr(0, closingBracket + 1);
    }
    else {
        size_t colon = authority.rfind(':');

        if (colon != string::npos)
            authority = authority.substr(0, colon);

        info.host = authority;
    }

    info.host = toLowerCopy(info.host);

    while (!info.host.empty() && info.host.back() == '.')
        info.host.pop_back();

    if (info.host.empty() || info.host.find('.') == string::npos) {
        info.error = "The hostname is missing or incomplete.";
        return info;
    }

    if (authorityEnd != string::npos &&
        working[authorityEnd] == '/') {
        size_t pathEnd = working.find_first_of("?#", authorityEnd);

        info.path = working.substr(
            authorityEnd,
            pathEnd == string::npos
                ? string::npos
                : pathEnd - authorityEnd
        );
    }

    info.valid = true;
    return info;
}

// ------------------ LEVENSHTEIN ALGORITHM ------------------

// Calculates the minimum number of character edits needed
// to change one string into another.
int levenshteinDistance(const string& first, const string& second) {
    int rows = static_cast<int>(first.size()) + 1;
    int cols = static_cast<int>(second.size()) + 1;

    vector<vector<int>> table(rows, vector<int>(cols, 0));

    for (int i = 0; i < rows; i++)
        table[i][0] = i;

    for (int j = 0; j < cols; j++)
        table[0][j] = j;

    for (int i = 1; i < rows; i++) {
        for (int j = 1; j < cols; j++) {
            int cost = (first[i - 1] == second[j - 1]) ? 0 : 1;

            table[i][j] = min({
                table[i - 1][j] + 1,       // deletion
                table[i][j - 1] + 1,       // insertion
                table[i - 1][j - 1] + cost // substitution
            });
        }
    }

    return table[rows - 1][cols - 1];
}

// -------------------- TRUSTED DOMAIN CHECK --------------------

void checkTrustedDomain(
    const string& host,
    bool& exactMatch,
    string& closestDomain,
    int& bestDistance
) {
    exactMatch = false;
    bestDistance = 1000000;

    string checkedHost = host;

    if (checkedHost.rfind("www.", 0) == 0)
        checkedHost = checkedHost.substr(4);

    for (int i = 0; i < TRUSTED_DOMAIN_COUNT; i++) {
        if (checkedHost == TRUSTED_DOMAINS[i]) {
            exactMatch = true;
            closestDomain = TRUSTED_DOMAINS[i];
            bestDistance = 0;
            return;
        }
    }

    for (int i = 0; i < TRUSTED_DOMAIN_COUNT; i++) {
        int distance = levenshteinDistance(
            checkedHost,
            TRUSTED_DOMAINS[i]
        );

        if (distance < bestDistance) {
            bestDistance = distance;
            closestDomain = TRUSTED_DOMAINS[i];
        }
    }
}

// ----------------------- RISK ENGINE -----------------------

string categoryForScore(int score) {
    if (score < 25)
        return "LOW";
    else if (score < 50)
        return "MEDIUM";
    else if (score < 75)
        return "HIGH";
    else
        return "CRITICAL";
}

bool containsAny(
    const string& text,
    const string words[],
    int wordCount
) {
    for (int i = 0; i < wordCount; i++) {
        if (text.find(words[i]) != string::npos)
            return true;
    }

    return false;
}

bool looksLikeIPv4(const string& host) {
    int dots = 0;
    bool hasDigit = false;

    for (char c : host) {
        if (c == '.')
            dots++;
        else if (isdigit(static_cast<unsigned char>(c)))
            hasDigit = true;
        else
            return false;
    }

    return dots == 3 && hasDigit;
}

AnalysisResult analyzeUrl(const string& input) {
    AnalysisResult result;
    result.submittedUrl = trimCopy(input);

    UrlInfo info = parseUrl(input);

    result.validUrl = info.valid;
    result.host = info.host;

    if (!info.valid) {
        result.riskScore = 100;
        result.riskCategory = "INVALID";
        result.explanation = info.error;

        result.warnings.push_back({
            "URL parsing failed: " + info.error,
            100
        });

        return result;
    }

    bool exactMatch = false;
    string closestDomain;
    int editDistance = -1;

    checkTrustedDomain(
        info.host,
        exactMatch,
        closestDomain,
        editDistance
    );

    result.exactTrustedMatch = exactMatch;
    result.similarTrustedDomain = closestDomain;

    // This helper adds a warning and its weighted points.
    auto addWarning = [&result](const string& message, int points) {
        result.warnings.push_back({ message, points });
        result.riskScore += points;
    };

    string fullUrl = toLowerCopy(info.normalizedUrl);

    // Check for @ inside the URL authority.
    size_t schemeEnd = info.normalizedUrl.find("://");
    size_t authorityEnd = info.normalizedUrl.find_first_of(
        "/?#",
        schemeEnd + 3
    );

    string authority = info.normalizedUrl.substr(
        schemeEnd + 3,
        authorityEnd == string::npos
            ? string::npos
            : authorityEnd - (schemeEnd + 3)
    );

    if (authority.find('@') != string::npos) {
        addWarning(
            "The URL authority contains '@', which can obscure the actual host.",
            20
        );
    }

    if (looksLikeIPv4(info.host) ||
        (!info.host.empty() && info.host[0] == '[')) {
        addWarning(
            "The URL uses an IP-address host instead of a regular domain.",
            20
        );
    }

    if (info.scheme != "https") {
        addWarning("The URL does not use HTTPS.", 10);
    }

    if (info.normalizedUrl.size() > 100) {
        addWarning("The URL is unusually long (over 100 characters).", 10);
    }

    int dotCount = 0;

    for (char c : info.host) {
        if (c == '.')
            dotCount++;
    }

    if (dotCount >= 4) {
        addWarning(
            "The hostname contains many dot-separated levels.",
            15
        );
    }

    const string suspiciousWords[] = {
        "login", "verify", "update", "secure", "account",
        "password", "signin", "confirm", "wallet", "banking"
    };

    if (containsAny(fullUrl, suspiciousWords, 10)) {
        addWarning(
            "The URL contains a term commonly used in account-verification lures.",
            10
        );
    }

    if (info.host.find("xn--") != string::npos) {
        addWarning(
            "The hostname contains an internationalized/punycode label.",
            15
        );
    }

    if (info.host.find('-') != string::npos) {
        addWarning(
            "The hostname contains a hyphen; inspect the domain carefully.",
            5
        );
    }

    if (!exactMatch &&
        editDistance >= 0 &&
        editDistance <= 2 &&
        info.host.size() >= 6) {
        addWarning(
            "The domain is very similar to a listed trusted domain: " +
            closestDomain,
            35
        );
    }

    if (result.riskScore > 100)
        result.riskScore = 100;

    result.riskCategory = categoryForScore(result.riskScore);

    if (result.warnings.empty()) {
        result.explanation =
            "No configured warning rules were triggered. This does not guarantee safety.";
    }
    else {
        result.explanation =
            "The score is based on the warning indicators listed above. Review the domain independently.";
    }

    return result;
}

// ---------------------- DISPLAY ANALYSIS ----------------------

void displayResult(const AnalysisResult& result) {
    cout << "\n========== PHISHNET / URL ANALYSIS ==========\n";

    cout << "Submitted URL : " << result.submittedUrl << '\n';
    cout << "Extracted host: "
         << (result.host.empty() ? "N/A" : result.host) << '\n';

    cout << "URL parsed    : "
         << (result.validUrl ? "Yes" : "No") << '\n';

    cout << "Trusted match : "
         << (result.exactTrustedMatch
             ? "Exact match in built-in list"
             : "No exact match") << '\n';

    if (!result.similarTrustedDomain.empty() &&
        !result.exactTrustedMatch) {
        cout << "Closest listed domain: "
             << result.similarTrustedDomain << '\n';
    }

    cout << "Risk score    : "
         << result.riskScore << " / 100\n";

    cout << "Risk category : "
         << result.riskCategory << '\n';

    cout << "\nDetected indicators:\n";

    if (result.warnings.empty()) {
        cout << "- No configured warning rules were triggered.\n";
    }

    for (size_t i = 0; i < result.warnings.size(); i++) {
        const WarningItem* warning = &result.warnings[i];

        cout << "- " << warning->message
             << " (+" << warning->points << " points)\n";
    }

    cout << "\nExplanation: " << result.explanation << '\n';
    cout << "Reminder: A low score is not proof that a website is safe.\n";
}

// ----------------------- FILE HANDLING -----------------------

// Saves one analysis to the local history file.
bool saveAnalysis(const AnalysisResult& result) {
    ofstream out(HISTORY_FILE, ios::app);

    if (!out)
        return false;

    out << quoted(result.submittedUrl) << ' '
        << quoted(result.host) << ' '
        << result.validUrl << ' '
        << result.exactTrustedMatch << ' '
        << quoted(result.similarTrustedDomain) << ' '
        << result.riskScore << ' '
        << quoted(result.riskCategory) << ' '
        << quoted(result.explanation) << ' '
        << result.warnings.size();

    for (size_t i = 0; i < result.warnings.size(); i++) {
        const WarningItem* warning = &result.warnings[i];

        out << ' '
            << quoted(warning->message)
            << ' '
            << warning->points;
    }

    out << '\n';
    return static_cast<bool>(out);
}

// Loads all previously saved analyses.
vector<AnalysisResult> loadHistory() {
    vector<AnalysisResult> history;
    ifstream in(HISTORY_FILE);

    if (!in)
        return history;

    AnalysisResult item;

    while (in >> quoted(item.submittedUrl)
              >> quoted(item.host)
              >> item.validUrl
              >> item.exactTrustedMatch
              >> quoted(item.similarTrustedDomain)
              >> item.riskScore
              >> quoted(item.riskCategory)
              >> quoted(item.explanation)) {

        size_t warningCount = 0;

        if (!(in >> warningCount))
            break;

        item.warnings.clear();

        for (size_t i = 0; i < warningCount; i++) {
            WarningItem warning;

            if (!(in >> quoted(warning.message) >> warning.points))
                break;

            item.warnings.push_back(warning);
        }

        history.push_back(item);
    }

    return history;
}

// Exports the latest analysis as a readable text report.
bool exportReport(const AnalysisResult& result) {
    ofstream out(REPORT_FILE);

    if (!out)
        return false;

    out << "========== PHISHNET INVESTIGATION REPORT ==========\n";
    out << "Submitted URL : " << result.submittedUrl << '\n';
    out << "Extracted host: "
        << (result.host.empty() ? "N/A" : result.host) << '\n';

    out << "URL parsed    : "
        << (result.validUrl ? "Yes" : "No") << '\n';

    out << "Trusted match : "
        << (result.exactTrustedMatch
            ? "Exact match in built-in list"
            : "No exact match") << '\n';

    if (!result.similarTrustedDomain.empty()) {
        out << "Closest listed domain: "
            << result.similarTrustedDomain << '\n';
    }

    out << "Risk score    : " << result.riskScore << " / 100\n";
    out << "Risk category : " << result.riskCategory << '\n';
    out << "Explanation   : " << result.explanation << "\n\n";

    out << "Detected indicators:\n";

    if (result.warnings.empty())
        out << "- No configured warning rules were triggered.\n";

    for (size_t i = 0; i < result.warnings.size(); i++) {
        const WarningItem* warning = &result.warnings[i];

        out << "- " << warning->message
            << " (+" << warning->points << " points)\n";
    }

    out << "\nDISCLAIMER: PhishNet is an educational, offline, rule-based "
        << "screening tool. It does not visit submitted URLs, verify website "
        << "ownership, query live threat-intelligence feeds, or guarantee "
        << "that a URL is safe or malicious.\n";

    return static_cast<bool>(out);
}

// ----------------------- MENU FUNCTIONS -----------------------

int readMenuChoice() {
    string line;

    cout << "Enter your choice: ";
    getline(cin, line);

    try {
        size_t used = 0;
        int choice = stoi(line, &used);

        if (used == line.size())
            return choice;
    }
    catch (...) {
        // Invalid menu input is handled by returning -1.
    }

    return -1;
}

void analyzeMenu(AnalysisResult& latest, bool& hasLatest) {
    string url;

    cout << "\nPaste a URL to analyze (do not open it): ";
    getline(cin, url);

    latest = analyzeUrl(url);
    hasLatest = true;

    displayResult(latest);

    if (saveAnalysis(latest))
        cout << "\nInvestigation saved to " << HISTORY_FILE << '\n';
    else
        cout << "\nWarning: Could not save investigation history.\n";
}

void historyMenu() {
    vector<AnalysisResult> history = loadHistory();

    cout << "\n========== INVESTIGATION HISTORY ==========\n";

    if (history.empty()) {
        cout << "No saved investigations found.\n";
        return;
    }

    for (size_t i = 0; i < history.size(); i++) {
        const AnalysisResult* item = &history[i];

        cout << i + 1 << ". "
             << item->submittedUrl
             << " | Score: " << item->riskScore
             << " | " << item->riskCategory << '\n';
    }

    cout << "Total saved investigations: "
         << history.size() << '\n';
}

void statisticsMenu() {
    vector<AnalysisResult> history = loadHistory();

    int low = 0;
    int medium = 0;
    int high = 0;
    int critical = 0;
    int invalid = 0;
    int highest = 0;

    for (size_t i = 0; i < history.size(); i++) {
        const AnalysisResult* item = &history[i];

        if (item->riskCategory == "LOW")
            low++;
        else if (item->riskCategory == "MEDIUM")
            medium++;
        else if (item->riskCategory == "HIGH")
            high++;
        else if (item->riskCategory == "CRITICAL")
            critical++;
        else
            invalid++;

        if (item->riskScore > highest)
            highest = item->riskScore;
    }

    cout << "\n========== SCAN STATISTICS ==========\n";
    cout << "Total scans       : " << history.size() << '\n';
    cout << "Low risk          : " << low << '\n';
    cout << "Medium risk       : " << medium << '\n';
    cout << "High risk         : " << high << '\n';
    cout << "Critical risk     : " << critical << '\n';
    cout << "Invalid URLs      : " << invalid << '\n';
    cout << "Highest risk score: " << highest << " / 100\n";
}

void exportMenu(const AnalysisResult& latest, bool hasLatest) {
    if (!hasLatest) {
        cout << "\nAnalyze a URL first; there is no latest report to export.\n";
        return;
    }

    if (exportReport(latest))
        cout << "\nReport exported successfully: "
             << REPORT_FILE << '\n';
    else
        cout << "\nCould not export the report.\n";
}

// --------------------------- MAIN ---------------------------

int main() {
    AnalysisResult latest;
    bool hasLatest = false;
    int choice = 0;

    do {
        cout << "\n";
        cout << "====================================================\n";
        cout << "                       PHISHNET                     \n";
        cout << "       Intelligent Phishing URL Detection           \n";
        cout << "====================================================\n";

        cout << "1. Analyze a URL\n";
        cout << "2. View Investigation History\n";
        cout << "3. View Scan Statistics\n";
        cout << "4. Export Latest Report\n";
        cout << "5. Exit\n";

        cout << "====================================================\n";

        choice = readMenuChoice();

        switch (choice) {
        case 1:
            analyzeMenu(latest, hasLatest);
            break;

        case 2:
            historyMenu();
            break;

        case 3:
            statisticsMenu();
            break;

        case 4:
            exportMenu(latest, hasLatest);
            break;

        case 5:
            cout << "\nThank you for using PhishNet!\n";
            break;

        default:
            cout << "\nInvalid choice. Enter a number from 1 to 5.\n";
        }

    } while (choice != 5);

    return 0;
}
return <>
