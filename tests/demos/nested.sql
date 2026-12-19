-- One graph recursively uses its own revision for both branch and leaf runs.
-- Root and branch each consume their whole local allowance when spawning two children.
SELECT harness.publish($json${"name":"demo-nested","definition":{
  "start":"decide","edges":[
    {"from":"decide","command":"split","to":"join","kind":"fork",
     "when":"$.input.role == \"root\"", "children":[
       {"revision":"self","input":{"role":"branch"}}, {"revision":"self","input":{"role":"peer"}}]},
    {"from":"decide","command":"split","to":"join","kind":"fork",
     "when":"$.input.role == \"branch\"", "children":[
       {"revision":"self","input":{"role":"left"}}, {"revision":"self","input":{"role":"right"}}]},
    {"from":"decide","command":"help","to":"waiting","kind":"effect",
     "when":"$.input.role == \"left\"", "recipient":"demo.nested.echo","key":"demo-nested-left",
     "payload":{"answer":"left result"},
     "capabilities":{"fenced":true,"idempotent":true,"readback":true,"quiescence":true,"cancellation":false,"attribution":true}},
    {"from":"decide","command":"help","to":"waiting","kind":"effect",
     "when":"$.input.role == \"peer\"", "recipient":"demo.nested.echo","key":"demo-nested-peer",
     "payload":{"answer":"peer result"},
     "capabilities":{"fenced":true,"idempotent":true,"readback":true,"quiescence":true,"cancellation":false,"attribution":true}},
    {"from":"waiting","command":"finish","to":"done","kind":"finish","value":"left result",
     "when":"$.input.role == \"left\" && exists($.observations[*] ? (@.report == \"committed\" && @.value.answer == \"left result\"))"},
    {"from":"waiting","command":"finish","to":"done","kind":"finish","value":"peer result",
     "when":"$.input.role == \"peer\" && exists($.observations[*] ? (@.report == \"committed\" && @.value.answer == \"peer result\"))"},
    {"from":"decide","command":"finish","to":"done","kind":"finish","value":"right result",
     "when":"$.input.role == \"right\""},
    {"from":"join","command":"collect","to":"collected","kind":"join"},
    {"from":"collected","command":"finish","to":"done","kind":"finish"}
  ]}}$json$::jsonb) AS definition \gset
SELECT harness.admit('{"name":"demo-nested","input":{"role":"root"},"budget":1}') AS short \gset
SELECT harness.admit('{"name":"demo-nested","input":{"role":"root"},"budget":2}') AS root \gset
SELECT harness.step(jsonb_build_object('run', (:'root'::jsonb)->'run', 'command', 'split')) AS root_fork \gset
SELECT harness.step(jsonb_build_object('run', (:'root_fork'::jsonb)->'children'->0, 'command', 'split')) AS branch_fork \gset
SELECT harness.step(jsonb_build_object('run', (:'branch_fork'::jsonb)->'children'->0, 'command', 'help')) AS left_wait \gset
SELECT harness.step(jsonb_build_object('run', (:'root_fork'::jsonb)->'children'->1, 'command', 'help')) AS peer_wait \gset
SELECT jsonb_build_object('definition', :'definition'::jsonb, 'short', :'short'::jsonb,
                          'root', :'root'::jsonb, 'root_fork', :'root_fork'::jsonb,
                          'branch_fork', :'branch_fork'::jsonb, 'left_wait', :'left_wait'::jsonb,
                          'peer_wait', :'peer_wait'::jsonb);
