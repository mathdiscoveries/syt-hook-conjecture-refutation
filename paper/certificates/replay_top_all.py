#!/usr/bin/env python3
"""Entry point for the top_all clean-room C certificate replay."""
import sys
from replay_cert import main

if __name__ == "__main__":
    sys.exit(main(["-m", "top_all", *sys.argv[1:]]))
