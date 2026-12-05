#!/usr/bin/env python3
"""Scan public files for accidental private data."""

from pathlib import Path
import gzip
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
PATTERNS = {
    "private home path": re.compile(r"/(?:home|Users)/[A-Za-z0-9_.@ -]+/|/(?:root)/|[A-Za-z]:\\Users\\[^\\\r\n]+\\"),
    "local proxy endpoint": re.compile(r"(?:https?|socks[45]h?)://(?:localhost|127\.0\.0\.1|\[::1\]):[0-9]{2,5}"),
    "GitHub credential": re.compile(r"(?:gh[pousr]_[A-Za-z0-9]{30,}|github_pat_[A-Za-z0-9_]{30,})"),
    "API credential": re.compile(r"\bsk-(?:proj-|ant-(?:api\d+-)?)?[A-Za-z0-9_-]{24,}|\bAIza[A-Za-z0-9_-]{35}\b"),
    "AWS access key": re.compile(r"\b(?:AKIA|ASIA)[A-Z0-9]{16}\b"),
    "private key": re.compile(r"-----BEGIN (?:RSA |OPENSSH |EC )?PRIVATE KEY-----"),
    "credential in URL": re.compile(r"https?://[^\s/@]+:[^\s/@]+@"),
}


def main() -> None:
    names = subprocess.check_output(
        ["git", "ls-files", "--cached", "--others", "--exclude-standard", "-z"], cwd=ROOT
    ).decode().split("\0")
    failures = []
    checked = 0
    compressed = 0
    for name in sorted(set(names) - {""}):
        path = ROOT / name
        if path.is_symlink():
            failures.append(f"Review symlink before publication: {name}")
            continue
        if not path.is_file():
            continue
        if path.name.startswith(".env") or path.suffix in {".pem", ".key"} or path.name in {"id_rsa", "id_ed25519", ".publication-local.json"}:
            failures.append(f"Sensitive filename: {name}")
        if path.stat().st_size >= 95_000_000:
            failures.append(f"Oversized public file: {name}")
            continue
        try:
            raw = path.read_bytes()
            if path.suffix == ".gz":
                if len(raw) < 10 or raw[3] & 0x18:
                    failures.append(f"Gzip filename or comment metadata: {name}")
                raw = gzip.decompress(raw)
                compressed += 1
            text = raw.decode("utf-8")
        except (UnicodeError, OSError, EOFError):
            failures.append(f"Unable to inspect publication file as text: {name}")
            continue
        checked += 1
        for label, pattern in PATTERNS.items():
            if pattern.search(text):
                failures.append(f"{label}: {name}")
    if failures:
        raise SystemExit("\n".join(failures))
    print(f"Public-file scan passed for {checked} files, including {compressed} compressed text files. Review the public diff as well.")


if __name__ == "__main__":
    main()
