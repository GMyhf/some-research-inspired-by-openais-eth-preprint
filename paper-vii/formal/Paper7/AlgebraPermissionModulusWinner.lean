import Paper7.AlgebraPermissionModulusCandidate

/-! The chosen irreducible mask is the unique first passing mask
in the real enumeration. Different coefficient reads always select
one and the same polynomial. -/
namespace Paper7.PermissionModulusWinner
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter PermissionModulusPredicate PermissionModulusFold
  PermissionModulusTest PermissionModulusKernel PermissionModulusCandidate PermissionModulusWords
def earlier (e Q a:ℕ):Bool:=fold (· || ·) false (pass e Q) a
def chosen (e Q a:ℕ):Bool:=pass e Q a && !earlier e Q a
def emit (e Q k:ℕ):Bool:=fold (· || ·) false (fun a=>chosen e Q a && PermissionModulusFactor.digit e a k) Q
theorem exists_ (e Q:ℕ) (he:0<e) (room:2^e≤Q):∃a,a<Q ∧ pass e Q a=true:=by
  obtain ⟨a,ha,irr⟩:=exists_monic e he;exact ⟨a,ha.trans_le room,(pass_iff e a Q he room).mpr irr⟩
def winner (e Q:ℕ) (he:0<e) (room:2^e≤Q):ℕ:=Nat.find (exists_ e Q he room)
theorem winner_spec (e Q:ℕ) (he:0<e) (room:2^e≤Q):
    let a:=winner e Q he room
    a<Q ∧ Irreducible (PermissionModulusWords.monic e a):=by
  have h:=Nat.find_spec (exists_ e Q he room)
  exact ⟨h.1,(pass_iff e _ Q he room).mp h.2⟩
theorem picked (e Q a:ℕ) (he:0<e) (room:2^e≤Q) (ha:a<Q):chosen e Q a=true ↔ a=winner e Q he room:=by
  simp only [chosen,Bool.and_eq_true,Bool.not_eq_true',←Bool.not_eq_true,earlier,some_]
  let ex:=exists_ e Q he room;let m:=Nat.find ex
  have active:=Nat.find_spec ex
  constructor
  · rintro ⟨hit,lower⟩
    have upper:m≤a:=Nat.find_min' ex ⟨ha,hit⟩
    change a=m
    by_contra ne;exact lower ⟨m,by omega,active.2⟩
  · rintro rfl;refine ⟨active.2,?_⟩
    rintro ⟨k,hk,hit⟩;exact Nat.find_min ex hk ⟨hk.trans active.1,hit⟩
theorem emitted (e Q k:ℕ) (he:0<e) (room:2^e≤Q):emit e Q k=PermissionModulusFactor.digit e (winner e Q he room) k:=by
  apply Bool.eq_iff_iff.mpr
  rw [emit,some_]
  let a:=winner e Q he room;have h: a<Q:=(winner_spec e Q he room).1
  constructor
  · rintro ⟨n,hn,hit⟩;simp only [Bool.and_eq_true] at hit;obtain ⟨eq,bit⟩:=hit;exact (picked e Q n he room hn).mp eq ▸ bit
  · intro bit;exact ⟨a,h,by rw [Bool.and_eq_true];exact ⟨(picked e Q a he room h).mpr rfl,bit⟩⟩

def earlierT (D e Q a:Term h):Test h:=.sweep a (· || ·) false (passT D.up e.up Q.up index)
def chosenT (D e Q a:Term h):Test h:=.binary (· && ·) (passT D e Q a) (negT (earlierT D e Q a))
def emitT (D e Q k:Term h):Test h:=.sweep Q (· || ·) false (.binary (· && ·) (chosenT D.up e.up Q.up index) (limited D.up e.up index k.up))

theorem chosen_code (D e Q a:Term h) (v:Fin h→ℕ) (raw:ℤ→Bool) (data:Data (D.eval v) (Q.eval v) raw)
    (width:e.eval v≤D.eval v) (ha:a.eval v<Q.eval v):
    Correct (chosenT D e Q a) v (PermissionModulusDigits.dest (D.eval v) (Q.eval v)) raw (chosen (e.eval v) (Q.eval v) (a.eval v)):=by
  apply PermissionModulusTest.pair _ (candidate D e Q a v raw data width ha)
  apply neg;apply sweep;intro i hi
  have got:=candidate D.up e.up Q.up index (extend v i) raw (by simpa only [Term.lifted] using data)
    (by simpa only [Term.lifted] using width) (by simpa only [Term.lifted,idx] using hi.trans ha)
  simpa only [Term.lifted,idx] using got
theorem full (D e Q k:Term h) (v:Fin h→ℕ) (raw:ℤ→Bool) (data:Data (D.eval v) (Q.eval v) raw)
    (width:e.eval v≤D.eval v):
    Correct (emitT D e Q k) v (PermissionModulusDigits.dest (D.eval v) (Q.eval v)) raw (emit (e.eval v) (Q.eval v) (k.eval v)):=by
  apply sweep;intro i hi
  have good:=chosen_code D.up e.up Q.up index (extend v i) raw (by simpa only [Term.lifted] using data)
    (by simpa only [Term.lifted] using width) (by simpa only [Term.lifted,idx] using hi)
  have bit:=low D.up e.up index k.up (extend v i) (Q:=Q.up.eval (extend v i)) raw (by simpa only [Term.lifted] using data)
    (by simpa only [Term.lifted] using width) (by simpa only [idx,Term.lifted] using hi)
  simpa only [Term.lifted,idx] using PermissionModulusTest.pair (· && ·) good bit
#print axioms emitted
#print axioms full
end Paper7.PermissionModulusWinner
