import Paper7.DNNFOriginalEmit
import Paper7.FinitePrecisionStreamLists

/-! A source file contains only the named bags of the ordinary rooted tree
and its original signed clauses. Prefix tree tokens identify every attachment
and bag. The decoder recovers their actual order and rejects trailing tokens. -/
namespace Paper7.DNNF.OrdinarySource
open BitStream DefinitionalCNF OrdinaryTree

inductive Shape (V : Type) where
  | bag (labels : List V)
  | attach (p q : Shape V)

namespace Shape
variable {V : Type}

abbrev Token (V : Type) := Unit ⊕ List V

def tokens : Shape V → List (Token V)
  | .bag b => [.inr b]
  | .attach p q => .inl () :: (p.tokens ++ q.tokens)

def load : ℕ → List (Token V) → Option (Shape V × List (Token V))
  | 0, _ | _+1, [] => none
  | _+1, .inr b :: rest => some (.bag b,rest)
  | fuel+1, .inl _ :: rest => do
    let (p,more) ← load fuel rest
    let (q,tail) ← load fuel more
    return (.attach p q,tail)

theorem load_correct (t : Shape V) (tail : List (Token V)) (fuel : ℕ)
    (enough : t.tokens.length ≤ fuel) :
    load fuel (t.tokens ++ tail) = some (t,tail) := by
  induction t generalizing tail fuel with
  | bag b =>
    cases fuel with
    | zero => simp [tokens] at enough
    | succ => rfl
  | attach p q hp hq =>
    cases fuel with
    | zero => simp [tokens] at enough
    | succ fuel =>
      simp only [tokens,List.length_cons,List.length_append] at enough
      simp [tokens,List.append_assoc,load,hp _ fuel (by omega),hq _ fuel (by omega)]

def tokenCodec (a : Codec V) : Codec (Token V) := Codec.unit.either (sequence a)

def codec (a : Codec V) : Codec (Shape V) where
  put t tail := (sequence (tokenCodec a)).put t.tokens tail
  parse tape := do
    let (ts,rest) ← (sequence (tokenCodec a)).parse tape
    let (t,extra) ← load ts.length ts
    if extra.isEmpty then return (t,rest) else none
  size t := (sequence (tokenCodec a)).size t.tokens
  parse_put := by
    intro t rest
    have h := load_correct t [] t.tokens.length le_rfl
    rw [List.append_nil] at h
    simp [(sequence (tokenCodec a)).parse_put,h]
  length_put := fun t tail => (sequence (tokenCodec a)).length_put t.tokens tail

def asTree [DecidableEq V] : Shape V → OrdinaryTree.Tree V
  | .bag vs => .single ⟨vs.toFinset,∅⟩
  | .attach p q => .attach p.asTree q.asTree

theorem bag_count [DecidableEq V] (t : Shape V) : t.asTree.size ≤ t.tokens.length := by
  induction t with
  | bag b => exact le_rfl
  | attach p q hp hq =>
    simp only [asTree,OrdinaryTree.Tree.size,tokens,List.length_cons,List.length_append]
    omega

end Shape

def sourceCodec (a : Codec V) := (Shape.codec a).pair (BitStream.formula a)

theorem source_round_trip (a : Codec V) (t : Shape V) (F : CNF V) :
    (sourceCodec a).parse ((sourceCodec a).bits (t,F)) = some ((t,F),[]) :=
  (sourceCodec a).parse_bits _

end Paper7.DNNF.OrdinarySource

#print axioms Paper7.DNNF.OrdinarySource.Shape.load_correct
#print axioms Paper7.DNNF.OrdinarySource.Shape.bag_count
#print axioms Paper7.DNNF.OrdinarySource.source_round_trip
