import Lake
open Lake DSL
package refreshprofile
require mochi from "../../../spec"
lean_exe refresh_rows_profile where
  root := `RowsProfile
lean_exe snapshot_keys_profile where
  root := `SnapshotKeys
lean_exe open_projection_check where
  root := `OpenCheck

lean_exe cold_flags_check where
  root := `ColdFlagsCheck

lean_exe refresh_rows_hash_profile where
  root := `RowsHashProfile

lean_exe tree_reports_check where
  root := `TreeReportsCheck

lean_exe shared_join_check where
  root := `SharedJoinCheck

lean_exe refresh_land_profile where
  root := `RowsLandProfile

lean_exe refresh_rows_shared_profile where
  root := `RowsSharedProfile

lean_exe tree_cache_check where
  root := `TreeCacheCheck

lean_exe refresh_rows_tree_profile where
  root := `RowsTreeProfile

lean_exe boot_once_check where
  root := `BootOnceCheck
