# Attribution

The Lean files under `LeanEval/RamanujanPetersson/TauCeti/` are vendored from the Tau Ceti project
(https://github.com/TauCetiProject/TauCeti), released under the Apache License 2.0
(see `LICENSE` in this directory). Authors: The Tau Ceti contributors. Each file's header
records the upstream commit it was taken from. Files under `LeanEval/RamanujanPetersson/TauCeti/Compat/` are
compatibility lemmas copied (with minor adaptation) from Mathlib (Apache-2.0, Copyright (c)
Mathlib contributors).

Modifications: adapted to Mathlib 16edf57de79 / Lean v4.34.0-rc2 (an internal development), then to
Lean v4.35.0 / Mathlib 56a00585 for the LeanEval `stacks` configuration; module paths moved from
`TauCeti.*` to `LeanEval.RamanujanPetersson.TauCeti.*`; Lake options emulated with file-level `set_option`.
