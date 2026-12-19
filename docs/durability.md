# Recovery after a disconnect

PostgreSQL keeps the session, execution, granted attempts, and accepted
evidence. A client keeps its own delivery cursor. A runner needs a journal
that survives the loss of its connection or process.

## Client recovery

| Last observation | Next step |
| --- | --- |
| A command was queued locally | Wait for the matching receipt. The server may never have seen the request. |
| An admitted mutation lost its reply | Retry the same request ID and parameters. A new ID could start different work. |
| A preview arrived | Display it provisionally. Replace it with the durable message. |
| A durable event arrived | Store the event and its contiguous sequence number together before acknowledging delivery. |
| The connection closed | Attach after the last saved sequence. Check the attachment identity and replay order. |
| The server returned `CURSOR_EXPIRED` | Surface the retained floor and any archive hint. A client that skips the gap has incomplete history. |

An attachment is temporary. Keep the durable session ID across restarts.
Persist the original request before a mutation when the caller must recover
an unknown outcome. A replayed open can return the original session without
creating another attachment.

## Runner recovery

A grant names the session, execution, operation, attempt, generation, and
nonce. Validate the grant, obtain approval, and journal intent before
performing local work. Keep the evidence key distinct from the pairing key.
Retain the exact signed result until PostgreSQL acknowledges settlement.

A disconnect can fall between an external effect and its recorded result.
If that happens, reconcile the original attempt. A timeout, cancel message,
or stream close alone cannot establish whether the effect happened.
Automatically repeating a write in this state could apply it twice.

## Database boundary

The controller commits dispatch authority before releasing work, and ends
the transaction before awaiting the provider or runner. Split workers can
use asynchronous commits internally. The I/O worker holds durable replies
until the required WAL position has flushed on the primary. This describes
local durability. A replica or remote backup needs its own deployment plan.

See the [protocol](protocol.md), [Go client](../sdk/go/README.md),
[C++ client](../sdk/README.md), and [verification procedure](../application/VERIFICATION.md).
