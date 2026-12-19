# Extension upgrades

Version `0.0.1` ships a fresh install. Write the first migration when cutting
`0.0.2`.

1. Update the current schema in [../app/](../app/).
2. Add `harness--0.0.1--0.0.2.sql` in this directory.
3. Set the new application package version in [CMakeLists.txt](../../CMakeLists.txt)
   and add the migration to the application installation list.
4. Compare the upgraded catalog with a fresh install. Verify that the upgrade
   preserves intended data and durable state.
