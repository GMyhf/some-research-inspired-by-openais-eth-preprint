# Source overlay and dependency scope

checked-sources contains 452 source modules whose source hash and selected
object hash were paired by a prior verification receipt. The report records
the selected loader and project-relative provenance; an inventory row is
not an independent recompile. An additional 217 project module names are
listed without a matched source/object receipt in this inventory. They
were not copied into the verified overlay. Accordingly, this is not a
self-contained Lean project or a source audit of the full transitive
closure. It is meant to accompany the original locked local workspace.
See FINAL for the exact sources of the four independently rebuilt final
modules and AUDIT for the replay scope and prerequisites.
