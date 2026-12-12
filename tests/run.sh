#!/bin/sh
# Run the test-suite with macOS's built-in JavaScriptCore shell (no node needed).
cd "$(dirname "$0")/.." || exit 1
JSC=/System/Library/Frameworks/JavaScriptCore.framework/Versions/A/Helpers/jsc
if command -v node >/dev/null 2>&1; then exec node tests/test.js; fi
exec "$JSC" js/arith.js js/tate.js js/fibers.js js/eqparse.js tests/test.js
