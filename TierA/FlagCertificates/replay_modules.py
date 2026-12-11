"""Lean audit target  for the 25 flag duals."""

PREFIX = "TierA/FlagCertificates/Replay"
TARGET = f"{PREFIX}/Verified.lean"
AUDITS = {
    TARGET: [
        "FlagDual.certificateFor_valid",
        "FlagDual.certificateFor_edgeCount",
        "FlagDual.excludes_histogram",
    ]
}