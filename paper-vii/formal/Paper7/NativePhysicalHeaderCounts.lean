import Paper7.NativePhysicalPublicTokens
import Paper7.NativePhysicalLaneFields

/-! Two header dimensions are counts of actual occupied ports in the
selected group. Their unary symbols are emitted during the same slot
scan used for the original numeric and Boolean fields. -/
namespace Paper7.NativePhysicalSlots.File
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Stream
variable {a B E:ℕ}

def countedToken (l:Lane (Term k)) (row:Bool) (i:Fin 19):Plan k:=laneLoop l row (token (.parameter i.castSucc))
def headerPart (l:Lane (Term k)) (fields:Fin 19→Term k) (i:Fin 19):Plan k:=
  if i=5 then countedToken l false i else if i=13 then countedToken l true i else repeated i (fields i)
def measuredHeader (f:Fin 19→ℕ) (cols rows:ℕ) (i:Fin 19):ℕ:=
  if i=5 then cols else if i=13 then rows else f i

theorem counted_token (l:Lane (Term k)) (row:Bool) (i:Fin 19) (U:ℕ) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ)
    (e:Locations a B E) (Y X:Fin E→Bool) (z:Pairs a B) (p:Fin B) (d:Fin a) (g:Fin 64)
    (h:Located (l.val v) m C e Y X z p d g) (wide:2^a≤U):
    text_ U m C (countedToken l row i) v=(List.replicate (slots (laneMask row e z p d g)).length
      (.parameter i.castSucc:RawFamily.Token 20)).flatMap spelling:=by
  let t:RawFamily.Token 20:=.parameter i.castSucc
  apply Eq.trans _ (replicated (slots (laneMask row e z p d g)) t spelling)
  apply lane_ _ _ _ _ _ _ _ e Y X z p d g h wide
  intro j _;exact literal_ ..

theorem header_ (l:Lane (Term k)) (fields:Fin 19→Term k) (U:ℕ) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ)
    (e:Locations a B E) (Y X:Fin E→Bool) (z:Pairs a B) (p:Fin B) (d:Fin a) (g:Fin 64)
    (h:Located (l.val v) m C e Y X z p d g) (wide:2^a≤U) (inside:∀i,(fields i).eval v≤U) (i:Fin 19):
    let c:=(slots (colMask (fromEdges e) (symbols z d) d.val p g)).length
    let r:=(slots (rowMask (fromEdges e) (symbols z d) d.val p g)).length
    text_ U m C (headerPart l fields i) v=(List.replicate (measuredHeader (Family.Window.args fields v) c r i)
      (.parameter i.castSucc:RawFamily.Token 20)).flatMap spelling:=by
  dsimp only;rw [headerPart,measuredHeader]
  by_cases col:i=5
  · rw [if_pos col,if_pos col];exact counted_token l false i U v m C e Y X z p d g h wide
  · rw [if_neg col,if_neg col];by_cases row:i=13
    · rw [if_pos row,if_pos row];exact counted_token l true i U v m C e Y X z p d g h wide
    · rw [if_neg row,if_neg row];exact repeated_ i (fields i) v m C U (inside i)

end Paper7.NativePhysicalSlots.File
#print axioms Paper7.NativePhysicalSlots.File.header_
