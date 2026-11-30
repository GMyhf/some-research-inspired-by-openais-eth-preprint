import Paper7.DNNFOriginalPublicCellPayload

namespace Paper7.WordSimulation.MultiTape.Flat.Relative
open Interpreter

theorem arena_inside (c : Block (Fin n) (Fin o)) (pins : Fin n→ℕ) (base : ℕ) (fit : ∀i,pins i<base) :
    Inside (base+c.gates+o) (instantiated c pins base) := by
  have lo (j : ℕ) (bound : j<n+c.gates+o) : addresses pins base j<base+c.gates+o:=by
    by_cases h : j<n
    · have val:=fit ⟨j,h⟩;simp [addresses,h];omega
    · simp [addresses,h];omega
  intro r hr
  obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hr
  obtain ⟨a,b,d⟩:=inside c v hv
  exact ⟨lo _ a,lo _ b,lo _ d⟩

end Paper7.WordSimulation.MultiTape.Flat.Relative
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Cell
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.Interpreter

theorem payload_range (x y best extra b n : ℕ) (hx : x+n≤b) (hy : y+n≤b) (hb : best<b) (he : extra<b) :
    Flat.Inside (arena b n) (payloadRows x y best extra b n) := by
  induction n with
  | zero=>simp [payloadRows,Flat.Inside]
  | succ n ih=>
    have end_ : arena b (n+1)=arena b n+payload.gates+2:=by
      simp [arena,Nat.succ_mul,stride,Nat.add_assoc]
    have grow : b≤arena b n:=Nat.le_add_right _ _
    intro r hr
    rcases List.mem_append.mp hr with prev|last
    · exact Flat.extend_inside (by rw [end_];omega) (ih (by omega) (by omega)) r prev
    · rw [end_]
      apply Flat.Relative.arena_inside payload (digitKeys x y best extra n) (arena b n) _ r last
      intro j
      have low : digitKeys x y best extra n j<b:=by fin_cases j <;> simp [digitKeys] <;> omega
      exact low.trans_le grow

theorem row_range (x y c d t a : ℕ) (hx : x+a≤t) (hy : y+a≤t) (hc : c<t) (hd : d<t) :
    Flat.Inside (arena (startDigits t) a) (body x y c d t a) := by
  let b:=startDigits t
  let end_:=arena b a
  have lb : t+6≤b:=by dsimp [b,startDigits,flagBase];omega
  have be : b≤end_:=Nat.le_add_right _ _
  have flagLim (i : Fin 4) : keys c d t i<flagBase t:=by fin_cases i <;> simp [keys,flagBase] <;> omega
  intro r hr
  rcases List.mem_append.mp hr with first|bits
  · rcases List.mem_append.mp first with comps|flag
    · rcases List.mem_append.mp comps with less|greater
      · exact Flat.extend_inside (by change t+3≤end_;omega) (Compare.bounded x y t a hx hy) r less
      · exact Flat.extend_inside (by change t+3+3≤end_;omega) (Compare.bounded y x (t+3) a (by omega) (by omega)) r greater
    · exact Flat.extend_inside be (Flat.Relative.arena_inside flags (keys c d t) (flagBase t) flagLim) r flag
  · exact payload_range x y (flagAt t 0) (flagAt t 1) b a (hx.trans (by omega)) (hy.trans (by omega))
      (by dsimp [flagAt,b,startDigits];omega) (by dsimp [flagAt,b,startDigits];omega) r bits

theorem row_count (x y c d t a : ℕ) :
    (body x y c d t a).length=2*(4*a+1)+(flags.gates+3)+a*stride := by
  have digitsLen (x y best extra b n : ℕ) : (payloadRows x y best extra b n).length=n*stride:=by
    induction n with
    | zero=>rfl
    | succ n ih=>simp [payloadRows,ih,Flat.Relative.instantiated,Flat.Relative.length,stride,Nat.succ_mul]
  simp only [body,header,comparisons,List.length_append,Compare.count,Flat.Relative.instantiated,List.length_map,Flat.Relative.length,digitsLen]
  omega

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Cell
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Cell.row_range
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Cell.row_count
