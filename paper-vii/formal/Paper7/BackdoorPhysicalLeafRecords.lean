import Paper7.BackdoorPhysicalLeafLines
import Paper7.QuadraticVerifierPhysicalGateLabels
import Paper7.QuadraticVerifierPhysicalSerialize
import Paper7.QuadraticVerifierPhysicalGaussian

namespace Paper7.QuadraticVerifier.BackdoorCount.LeafSource.Pins
open Explicit RankReduction RankReduction.Physical NativeBinary CircuitLanguages.Preparation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
open ResidueVerdict

def rowStart (dest width:Term k):Term (k+1):=GateQueries.labelBase dest.up width.up (last k)
theorem start_value (dest width:Term k) (v:Fin k→ℕ) (i:ℕ):
    (rowStart dest width).eval (extend v i)=dest.eval v+i*width.eval v:=by
  simp only [rowStart,GateQueries.labelBase_value,Term.lifted,last_value]

def square (l:Layout k) (row d dest:Term k):Family k:=
  .each d (stripe l.up row.up d.up (last k) (rowStart dest d))

theorem square_done {l:Layout k} {L:Input n r} {B z:Support n} (s:Seen l v m cap L B z) (rr d dest:Term k)
    (row:Fin r) (ix:rr.eval v=row.val) (dim:d.eval v=Bᶜ.card) (high:cap≤dest.eval v):
    let out:=rows 0 m ((square l rr d dest).rows v);let p:=sampledRow L B z row
    (∀i j:Fin Bᶜ.card,out (dest.eval v+i.val*Bᶜ.card+j.val:ℕ)=Tape.bit (p.q i j)) ∧ agree (dest.eval v) out m:=by
  let p:=sampledRow L B z row
  let f:=fun i j=>if hi:i<Bᶜ.card then if hj:j<Bᶜ.card then Tape.bit (p.q ⟨i,hi⟩ ⟨j,hj⟩) else false else false
  have result_:=GateQueries.batch d _ v m (dest.eval v) Bᶜ.card f (by
    intro i hi old prior;let a:Fin Bᶜ.card:=⟨i,hi.trans_eq dim⟩;let y:=extend v i
    have addr:(rowStart dest d).eval (extend v i)=dest.eval v+i*Bᶜ.card:=by rw [start_value,dim]
    have seen:=s.keep (fun j h=>prior j (h.trans_le high))
    have run_:=stripe_done (seen.up i) rr.up d.up (last k) (rowStart dest d) row a ((Term.lifted ..).trans ix) ((Term.lifted ..).trans dim) (last_value ..) (by rw [addr];omega)
    constructor
    · intro j hj;let b:Fin Bᶜ.card:=⟨j,hj⟩
      simpa only [addr,f,dif_pos (hi.trans_eq dim),dif_pos hj] using run_.1 b
    · simpa only [addr] using run_.2)
  exact ⟨fun i j=>by simpa only [f,dif_pos i.isLt,dif_pos j.isLt] using result_.1 i.val (i.isLt.trans_eq dim.symm) j.val j.isLt,result_.2⟩

def record (l:Layout k) (j d dest:Term k):Family k:=
  let a:=next dest;let b:=a.plus d
  .seq (evaluate l j d d dest) (.seq (line l j d a) (square l j d b))
theorem record_done {l:Layout k} {L:Input n r} {B z:Support n} (s:Seen l v m cap L B z) (rr d dest:Term k)
    (row:Fin r) (ix:rr.eval v=row.val) (dim:d.eval v=Bᶜ.card) (high:cap≤dest.eval v):
    let out:=rows 0 m ((record l rr d dest).rows v);let p:=sampledRow L B z row
    (∀j<polyCells Bᶜ.card,out (dest.eval v+j:ℕ)=Tape.atCell p j) ∧ agree (dest.eval v) out m:=by
  let a:=next dest;let b:=a.plus d
  have a_ :a.eval v=dest.eval v+1:=rfl
  have b_ :b.eval v=dest.eval v+1+Bᶜ.card:=by change dest.eval v+1+d.eval v=_;rw [dim]
  let m1:=rows 0 m ((evaluate l rr d d dest).rows v);let m2:=rows 0 m1 ((line l rr d a).rows v);let m3:=rows 0 m2 ((square l rr d b).rows v)
  obtain ⟨c,keep⟩:=constant_read s rr d dest row ix dim high m (fun _ _=>rfl)
  change m1 (dest.eval v)=_ at c
  have s1:=s.keep (y:=m1) (fun j hj=>keep j (hj.trans_le high))
  obtain ⟨line_,keep'⟩:=line_done s1 rr d a row ix dim (by rw [a_];omega)
  have s2:=s1.keep (y:=m2) (fun j hj=>keep' j (by rw [a_];omega))
  obtain ⟨cells,keep''⟩:=square_done s2 rr d b row ix dim (by rw [b_];omega)
  change (∀j<polyCells Bᶜ.card,rows 0 m ((record l rr d dest).rows v) (dest.eval v+j:ℕ)=_) ∧ _
  simp only [record,Family.rows,rows_append]
  change (∀j<polyCells Bᶜ.card,m3 (dest.eval v+j:ℕ)=_) ∧ agree (dest.eval v) m3 m
  constructor
  · intro j hj;rcases addresses _ j hj with rfl|⟨i,rfl⟩|⟨⟨i,h⟩,rfl⟩
    · rw [Nat.add_zero,Tape.atCell,if_pos rfl]
      exact (keep'' _ (by rw [b_];omega)).trans ((keep' _ (by rw [a_];omega)).trans c)
    · rw [lin_cell];have add:dest.eval v+(1+i.val)=a.eval v+i.val:=by rw [a_];omega
      rw [add];exact (keep'' _ (by rw [b_,a_];have :=i.isLt;omega)).trans (line_ i)
    · rw [Tape.at_quad];convert cells i h using 2;simp only [Tape.quadAddr,b_];omega
  · intro j hj;exact (keep'' j (by rw [b_];omega)).trans ((keep' j (by rw [a_];omega)).trans (keep j hj))

end Paper7.QuadraticVerifier.BackdoorCount.LeafSource.Pins
#print axioms Paper7.QuadraticVerifier.BackdoorCount.LeafSource.Pins.record_done

