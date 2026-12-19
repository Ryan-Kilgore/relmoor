-- Lean.Json's object constructor indexes its map by String.compare, whose
-- implementation depends on Classical.choice at this pin. Keep that type out
-- of audited declarations; the generated command driver serializes this data.
inductive FindingValue where
  | null
  | bool (value : Bool)
  | str (value : String)
  | num (value : Int)
  | arr (items : List FindingValue)
  | obj (fields : List (String × FindingValue))

namespace FindingValue

class Encode (α : Type u) where
  encode : α → FindingValue

export Encode (encode)
instance : Encode FindingValue := ⟨id⟩
instance : Encode Bool := ⟨.bool⟩
instance : Encode String := ⟨.str⟩
instance : Encode Nat := ⟨fun n => .num n⟩
instance : Encode Int := ⟨.num⟩
instance [Encode α] : Encode (List α) := ⟨fun xs => .arr (xs.map encode)⟩
instance [Encode α] : Encode (Array α) := ⟨fun xs => encode xs.toList⟩
instance [Encode α] : Encode (Option α) := ⟨fun x => x.elim .null encode⟩
instance [Encode α] [Encode β] : Encode (α × β) := ⟨fun (a,b) => .arr [encode a, encode b]⟩

end FindingValue
