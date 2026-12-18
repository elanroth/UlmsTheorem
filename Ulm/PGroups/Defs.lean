import Ulm.PGroups.Heights

/-!
# Reduced abelian p-groups: legacy compatibility import

Historically the core algebra for reduced abelian `p`-groups lived in this file.
It now re-exports the reorganized `PGroups` layer:

- `Ulm.PGroups.Subgroups`
- `Ulm.PGroups.UlmSubgroups`
- `Ulm.PGroups.Heights`

Existing imports of `Ulm.PGroups.Defs` therefore continue to work while the
library is migrated to the new layout.
-/
