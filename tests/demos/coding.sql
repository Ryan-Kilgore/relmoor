-- A controller plans a harmless review, then waits for its addressed public result.
SELECT harness.publish($json${"name":"demo-coding","definition":{
  "start":"prompt","edges":[
    {"from":"prompt","command":"plan","to":"review","kind":"move","value":"review the example"},
    {"from":"review","command":"observe","to":"waiting","kind":"effect",
     "recipient":"demo.coding.echo","key":"demo-coding-review-a",
     "payload":{"finding":"off-by-one in example"},
     "capabilities":{"fenced":true,"idempotent":true,"readback":true,"quiescence":true,"cancellation":false,"attribution":true}},
    {"from":"waiting","command":"finish","to":"done","kind":"finish","value":"revise the example",
     "when":"exists($.observations[*] ? (@.report == \"committed\" && @.value.finding == \"off-by-one in example\"))"}
  ]}}$json$::jsonb) AS a \gset
SELECT harness.admit('{"name":"demo-coding","input":{"prompt":"review a toy loop"},"budget":0}') AS admitted \gset
SELECT harness.step(jsonb_build_object('run', (:'admitted'::jsonb)->'run', 'command', 'plan')) AS planned \gset
SELECT harness.step(jsonb_build_object('run', (:'admitted'::jsonb)->'run', 'command', 'observe')) AS waiting \gset

-- Replace the alias while A is waiting, not after it has finished.
SELECT harness.publish($json${"name":"demo-coding","definition":{
  "start":"prompt","edges":[
    {"from":"prompt","command":"finish","to":"done","kind":"finish","value":"record the revised policy"}
  ]}}$json$::jsonb) AS b \gset
SELECT harness.admit('{"name":"demo-coding","input":{"prompt":"review a toy loop"},"budget":0}') AS new_run \gset
SELECT harness.step(jsonb_build_object('run', (:'new_run'::jsonb)->'run', 'command', 'finish')) AS new_done \gset
SELECT jsonb_build_object('a', :'a'::jsonb, 'admitted', :'admitted'::jsonb,
                          'planned', :'planned'::jsonb, 'waiting', :'waiting'::jsonb,
                          'b', :'b'::jsonb, 'new_run', :'new_run'::jsonb, 'new_done', :'new_done'::jsonb);
