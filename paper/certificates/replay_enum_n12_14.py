#!/usr/bin/env python3
"""Entry point for the enum_n12_14 clean-room C certificate replay."""
import sys
from replay_cert import main

if __name__ == "__main__":
    sys.exit(main(["-m", "enum_n12_14", *sys.argv[1:]]))
