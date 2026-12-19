#pragma once

#include "postgres.h"
#include "lib/stringinfo.h"

/* Canonical provider tool item. A null destination only counts its bytes. */
size_t harness_tool_render(StringInfo dest, Datum call, Datum completion, const Datum channels[2]);

/* Render a settled chunk stream in the current SPI connection. */
size_t harness_tool_context_into(Datum operation, Datum call, Datum completion, char *out, size_t capacity);

struct HarnessRenderSpan {
    const unsigned char *data;
    size_t size;
    unsigned channel; /* One for stdout, two for stderr. */
};
size_t harness_tool_render_spans(StringInfo dest, Datum call, Datum completion,
                                const struct HarnessRenderSpan *, size_t count);
