import Paper7.BackdoorPhysicalLeafCoefficients
import Paper7.QuadraticVerifierPhysicalGateBatches

namespace Paper7.QuadraticVerifier.BackdoorCount.LeafSource.Pins
open Explicit RankReduction RankReduction.Physical NativeBinary CircuitLanguages.Preparation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
open ResidueVerdict

def atOffset (base:Term k):Term (k+1):=base.up.plus (last k)
theorem offset_value (base:Term k) (v:Fin k→ℕ) (i:ℕ):(atOffset base).eval (extend v i)=base.eval v+i:=by
  simp only [atOffset,Term.plus,Term.eval,Bin.eval,Term.lifted,last_value]

theorem each_bits (N base:Term k) (body:Family (k+1)) (v:Fin k→ℕ) (m:ℤ→Bool) (cap:ℕ) (f:ℕ→Bool)
    (below:cap≤base.eval v)
    (step_:∀i<N.eval v,Works cap body (atOffset base) (extend v i) m (f i)):
    let out:=rows 0 m ((Family.each N body).rows v)
    (∀i<N.eval v,out (base.eval v+i:ℕ)=f i) ∧ agree (base.eval v) out m:=by
  have h:=GateQueries.batch N body v m (base.eval v) 1 (fun i _=>f i) (by
    intro i hi old kept;obtain ⟨bit,prior⟩:=step_ i hi old (fun j hj=>kept j (hj.trans_le below))
    rw [offset_value] at bit prior
    refine ⟨?_,?_⟩
    · intro j hj;have j0:j=0:=by omega
      simpa only [Nat.mul_one,j0,Nat.add_zero] using bit
    · simpa only [Nat.mul_one] using prior)
  exact ⟨fun i hi=>by simpa only [Nat.mul_one,Nat.add_zero] using h.1 i hi 0 Nat.zero_lt_one,h.2⟩

def line (l:Layout k) (row d dest:Term k):Family k:=
  .each d (linear l.up row.up d.up (last k) (atOffset dest))
def stripe (l:Layout k) (row d i dest:Term k):Family k:=
  .each d (mixed l.up row.up d.up i.up (last k) (atOffset dest))

theorem line_done {l:Layout k} {L:Input n r} {B z:Support n} (s:Seen l v m cap L B z) (rr d dest:Term k)
    (row:Fin r) (ix:rr.eval v=row.val) (dim:d.eval v=Bᶜ.card) (high:cap≤dest.eval v):
    let out:=rows 0 m ((line l rr d dest).rows v);let p:=sampledRow L B z row
    (∀i:Fin Bᶜ.card,out (dest.eval v+i.val:ℕ)=Tape.bit (p.l i)) ∧ agree (dest.eval v) out m:=by
  let p:=sampledRow L B z row;let f:=fun i=>if h:i<Bᶜ.card then Tape.bit (p.l ⟨i,h⟩) else false
  have res:=each_bits d dest _ v m cap f high (by
    intro i hi;let c:Fin Bᶜ.card:=⟨i,hi.trans_eq dim⟩
    have lo:cap≤(atOffset dest).eval (extend v i):=by rw [offset_value];omega
    simpa only [f,dif_pos (hi.trans_eq dim)] using linear_read (s.up i) rr.up d.up (last k) (atOffset dest) row c
      ((Term.lifted ..).trans ix) ((Term.lifted ..).trans dim) (last_value ..) lo)
  refine ⟨?_,res.2⟩;intro i;simpa only [f,dif_pos i.isLt] using res.1 i.val (i.isLt.trans_eq dim.symm)

theorem stripe_done {l:Layout k} {L:Input n r} {B z:Support n} (s:Seen l v m cap L B z) (rr d it dest:Term k)
    (row:Fin r) (i:Fin Bᶜ.card) (ix:rr.eval v=row.val) (dim:d.eval v=Bᶜ.card) (index:it.eval v=i.val) (high:cap≤dest.eval v):
    let out:=rows 0 m ((stripe l rr d it dest).rows v);let p:=sampledRow L B z row
    (∀j:Fin Bᶜ.card,out (dest.eval v+j.val:ℕ)=Tape.bit (p.q i j)) ∧ agree (dest.eval v) out m:=by
  let p:=sampledRow L B z row;let f:=fun j=>if h:j<Bᶜ.card then Tape.bit (p.q i ⟨j,h⟩) else false
  have res:=each_bits d dest _ v m cap f high (by
    intro j hj;let c:Fin Bᶜ.card:=⟨j,hj.trans_eq dim⟩
    have lo:cap≤(atOffset dest).eval (extend v j):=by rw [offset_value];omega
    simpa only [f,dif_pos (hj.trans_eq dim)] using mixed_read (s.up j) rr.up d.up it.up (last k) (atOffset dest) row i c
      ((Term.lifted ..).trans ix) ((Term.lifted ..).trans dim) ((Term.lifted ..).trans index) (last_value ..) lo)
  refine ⟨?_,res.2⟩;intro j;simpa only [f,dif_pos j.isLt] using res.1 j.val (j.isLt.trans_eq dim.symm)

end Paper7.QuadraticVerifier.BackdoorCount.LeafSource.Pins
#print axioms Paper7.QuadraticVerifier.BackdoorCount.LeafSource.Pins.stripe_done

