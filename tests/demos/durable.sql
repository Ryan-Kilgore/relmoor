-- Queue a durable checkpoint effect; the test kills the worker after an unacknowledged application.
SELECT harness.publish($json${"name":"demo-durable","definition":{
  "start":"save","edges":[
    {"from":"save","command":"checkpoint","to":"resume","kind":"effect",
     "recipient":"demo.durable.echo","key":"demo-durable-checkpoint",
     "payload":{"checkpoint":"section-2"},
     "capabilities":{"fenced":true,"idempotent":true,"readback":true,"quiescence":true,"cancellation":false,"attribution":true}},
    {"from":"resume","command":"finish","to":"done","kind":"finish","value":"resumed at section-2",
     "when":"exists($.observations[*] ? (@.report == \"committed\" && @.value.checkpoint == \"section-2\"))"}
  ]}}$json$::jsonb) AS definition \gset
SELECT harness.admit('{"name":"demo-durable","input":{"document":"example"},"budget":0}') AS admitted \gset
SELECT harness.step(jsonb_build_object('run', (:'admitted'::jsonb)->'run', 'command', 'checkpoint')) AS waiting \gset
SELECT jsonb_build_object('definition', :'definition'::jsonb, 'admitted', :'admitted'::jsonb,
                          'waiting', :'waiting'::jsonb);
