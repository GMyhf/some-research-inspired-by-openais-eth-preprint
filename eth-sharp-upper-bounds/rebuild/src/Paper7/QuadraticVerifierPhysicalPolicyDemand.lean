import Paper7.QuadraticVerifierPhysicalPolicyMap

namespace Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open SharedCircuit TruthCNF CircuitLanguages.Preparation NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

def plus1 (i : Term k):=i.plus (.constant 1)
def updateBit (G flags edges h i j : Term k):Formula k:=
  let row:=numbered h G i;let e:=numbered edges G i j
  binary (· || ·) (.bit (row j)) (binary (· && ·) (binary (· || ·) (.bit (row i)) (.bit (flags.plus i))) (.bit e))

def nextRow (G flags edges h i : Term k):Family k:=
  ResidueSlices.paint G (labelBase h G (plus1 i))
    (updateBit G.up flags.up edges.up h.up i.up (last k))
def sweep (G flags edges h : Term k):Family k:=
  .seq (ResidueSlices.paint G h (.fixed false)) (.each G (nextRow G.up flags.up edges.up h.up (last k)))

def State (g b : ℕ) (f : ℕ→Bool) (e : ℕ→ℕ→Bool) (i : ℕ) (m : ℤ→Bool):Prop:=
  ∀r, r ≤ i → ∀j<g,m (b+r*g+j:ℕ)=demand f e (fun _=>false) r j

theorem step_row (G F E H I : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (f : ℕ→Bool) (e : ℕ→ℕ→Bool)
    (roomF:F.eval v+G.eval v≤H.eval v) (roomE:E.eval v+G.eval v*G.eval v≤H.eval v) (lo:I.eval v<G.eval v)
    (flags_ : ∀j<G.eval v,m (F.eval v+j:ℕ)=f j)
    (edges_ : ∀a<G.eval v,∀b<G.eval v,m (E.eval v+a*G.eval v+b:ℕ)=e a b)
    (old:State (G.eval v) (H.eval v) f e (I.eval v) m):
    let out:=rows 0 m ((nextRow G F E H I).rows v);let i:=I.eval v;let n:=G.eval v;let b:=H.eval v
    State n b f e (i+1) out ∧ agree b out m:=by
  let n:=G.eval v;let i:=I.eval v;let b:=H.eval v;let dst:=labelBase H G (plus1 I)
  have d:dst.eval v=b+(i+1)*n:=by rw [labelBase_value];rfl
  let P:=updateBit G.up F.up E.up H.up I.up (last k)
  have values (j : ℕ) (hj:j<n):P.Yields (CounterCode.Stmt.Emitter.extend v j) m (dst.eval v) (demand f e (fun _=>false) (i+1) j):=by
    let u:=CounterCode.Stmt.Emitter.extend v j
    have get_ (a : Term (k+1)) (at_ : ℕ) (val : Bool) (eq:a.eval u=at_) (safe:at_<dst.eval v) (read_:m at_=val):
        (Formula.bit a).Yields u m (dst.eval v) val:=by rw [←eq] at safe read_;exact bit_yields a u m safe read_
    have jp:(last k).eval u=j:=last_value ..
    have line_ (j : ℕ) (hj:j<n):b+i*n+j<dst.eval v:=by rw [d,Nat.succ_mul];omega
    have oldj:=get_ (numbered H.up G.up I.up (last k)) _ _ (by simp only [numbered_value,jp,u,Term.lifted];rfl) (line_ j hj) (old i le_rfl j hj)
    have oldi:=get_ (numbered H.up G.up I.up I.up) _ _ (by simp only [numbered_value,u,Term.lifted];rfl) (line_ i lo) (old i le_rfl i lo)
    have mark:=get_ (F.up.plus I.up) (F.eval v+i) (f i) (by change F.up.eval u+I.up.eval u=_;rw [Term.lifted,Term.lifted]) (by rw [d];omega) (flags_ i lo)
    have span:=within (E.eval v) n n i j lo hj
    have edge_:=get_ (numbered E.up G.up I.up (last k)) (E.eval v+i*n+j) (e i j) (by rw [numbered_value,jp,Term.lifted,Term.lifted,Term.lifted]) (span.trans_le (roomE.trans (by rw [d];omega))) (edges_ i lo j hj)
    exact binary_results _ _ _ oldj (binary_results _ _ _ (binary_results _ _ _ oldi mark) edge_)
  have paint:=ResidueSlices.painted G dst P v m (fun j hj=>(values j hj).1)
  refine ⟨?_,fun j hj=>paint.2 j (by rw [d];omega)⟩
  intro a ha j hj
  by_cases eq:a=i+1
  · subst a;rw [←d];exact (paint.1 ⟨j,hj⟩).trans (values j hj).2
  · have up:a ≤ i :=by omega
    have near:=Nat.mul_le_mul_right n up
    exact (paint.2 _ (by rw [d,Nat.succ_mul];change b+a*n+j<b+(i*n+n);omega)).trans (old a up j hj)

theorem sweep_value (G F E H : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (f : ℕ→Bool) (e : ℕ→ℕ→Bool)
    (roomF:F.eval v+G.eval v≤H.eval v) (roomE:E.eval v+G.eval v*G.eval v≤H.eval v)
    (flags_ : ∀j<G.eval v,m (F.eval v+j:ℕ)=f j) (edges_ : ∀a<G.eval v,∀b<G.eval v,m (E.eval v+a*G.eval v+b:ℕ)=e a b):
    let out:=rows 0 m ((sweep G F E H).rows v)
    State (G.eval v) (H.eval v) f e (G.eval v) out ∧ agree (H.eval v) out m:=by
  let first_:=ResidueSlices.paint G H (.fixed false);let mid:=rows 0 m (first_.rows v)
  have zero:=ResidueSlices.painted G H (.fixed false) v m (fun _ _=>trivial)
  let P:=fun i a=>State (G.eval v) (H.eval v) f e i a ∧ agree (H.eval v) a m
  have init:P 0 mid:=by
    refine ⟨?_,zero.2⟩;intro a ha j hj;have z:a=0:=by omega
    simpa only [z,Nat.zero_mul,Nat.add_zero] using zero.1 ⟨j,hj⟩
  let job:=nextRow G.up F.up E.up H.up (last k)
  have run_:=loop G job v mid P init (by
    intro i hi old prev;let u:=CounterCode.Stmt.Emitter.extend v i
    have vals:=step_row G.up F.up E.up H.up (last k) u old f e
      (by simpa only [u,Term.lifted] using roomF) (by simpa only [u,Term.lifted] using roomE)
      (by simpa only [u,last_value,Term.lifted] using hi)
      (by simp only [u,Term.lifted];intro j hj;exact (prev.2 _ (by omega)).trans (flags_ j hj))
      (by simp only [u,Term.lifted];intro a ha b hb;exact (prev.2 _ ((within _ _ _ _ _ ha hb).trans_le roomE)).trans (edges_ a ha b hb))
      (by simpa only [u,Term.lifted,last_value] using prev.1)
    simp only [u,Term.lifted,last_value] at vals
    exact ⟨vals.1,fun j hj=>(vals.2 j hj).trans (prev.2 j hj)⟩)
  simpa only [sweep,Family.rows,rows_append] using run_

end Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy.sweep_value

