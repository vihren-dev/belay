/* Operations missing from the pinned leansqlite low-level API. Link against
   its SQLite and use its connection lifetime, including on early returns. */
#include <lean/lean.h>
#include <sqlite3.h>
#include <string.h>

extern sqlite3 *leansqlite_get_connection(lean_object *);
extern sqlite3_stmt *leansqlite_get_stmt(lean_object *);

/* Give SQLite a private buffer that outlives the Lean byte array.
   sqlite3_deserialize frees it on failure or on close. SQLite recommends
   20 bytes of padding for untrusted images. */
LEAN_EXPORT lean_obj_res belay_load_image(b_lean_obj_arg conn, b_lean_obj_arg bytes) {
  size_t n = lean_sarray_size(bytes);
  if (n > INT64_MAX - 20) return lean_io_result_mk_ok(lean_box_uint32(SQLITE_TOOBIG));
  unsigned char *p = sqlite3_malloc64(n + 20);
  if (!p) return lean_io_result_mk_ok(lean_box_uint32(SQLITE_NOMEM));
  memcpy(p, lean_sarray_cptr(bytes), n);
  memset(p + n, 0, 20);
  int rc = sqlite3_deserialize(leansqlite_get_connection(conn), "main", p, n, n + 20,
      SQLITE_DESERIALIZE_FREEONCLOSE | SQLITE_DESERIALIZE_READONLY);
  return lean_io_result_mk_ok(lean_box_uint32(rc));
}

/* The binding's columnText stops at NUL. Request the UTF-8 bytes with
   their length, including for a database that uses UTF-16 on disk. */
LEAN_EXPORT lean_obj_res belay_text_bytes(b_lean_obj_arg statement, int32_t column) {
  sqlite3_stmt *stmt = leansqlite_get_stmt(statement);
  const unsigned char *text = sqlite3_column_text(stmt, column);
  if (!text)
    return lean_io_result_mk_error(lean_mk_io_error_other_error(SQLITE_NOMEM,
        lean_mk_string("Cannot read TEXT. Check the memory limit.")));
  int n = sqlite3_column_bytes(stmt, column);
  lean_object *result = lean_alloc_sarray(1, n, n);
  if (n) memcpy(lean_sarray_cptr(result), text, n);
  return lean_io_result_mk_ok(result);
}
