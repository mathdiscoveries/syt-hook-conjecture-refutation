#!/usr/bin/env python3
"""Entry point for the enum_n11 clean-room C certificate replay."""
import sys
from replay_cert import main

if __name__ == "__main__":
    sys.exit(main(["-m", "enum_n11", *sys.argv[1:]]))
