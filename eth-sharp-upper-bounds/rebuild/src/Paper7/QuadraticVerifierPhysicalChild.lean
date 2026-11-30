import Paper7.QuadraticVerifierPhysicalActions
import Paper7.QuadraticVerifierPhysicalSubstitution
import Paper7.QuadraticVerifierPhysicalSerialize

namespace Paper7.QuadraticVerifier.RankReduction.Physical
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

def outputBit (M a q p j : Term k):Formula k:=
  let N:=M.plus (.constant 1)
  serialize M j (newC N a q p) (newL N.up a.up q.up p.up (last k))
    (newQ N.up.up a.up.up q.up.up p.up.up (last k).up (last (k+1)))

theorem output_value (M a q p j : Term k) (v : Fin k→ℕ) (mem : ℤ→Bool) (dst : ℕ)
    (A Q : Poly (n+1)) (P : Fin (n+1)) (ea:Stored mem dst (a.eval v) A) (eq:Stored mem dst (q.eval v) Q)
    (dim:M.eval v=n) (ix:p.eval v=P.val) (within:j.eval v<polyCells n):
    (outputBit M a q p j).Yields v mem dst (Tape.atCell (replace (affinePart A) P Q) (j.eval v)):=by
  let N:=M.plus (.constant 1)
  have d:N.eval v=n+1:=by change M.eval v+1=n+1;rw [dim]
  refine serialized M j (newC N a q p) (newL N.up a.up q.up p.up (last k))
    (newQ N.up.up a.up.up q.up.up p.up.up (last k).up (last (k+1))) v mem dst (replace (affinePart A) P Q)
    dim within (constant_value N a q p v mem dst A Q P ea eq d ix) ?_ ?_
  · intro i;let V:=CounterCode.Stmt.Emitter.extend v i.val
    exact linear_entry N.up a.up q.up p.up (last k) V mem dst A Q P i (by simpa only [V,Term.lifted] using ea)
      (by simpa only [V,Term.lifted] using eq) (by simpa only [V,Term.lifted] using d)
      (by simpa only [V,Term.lifted] using ix) (last_value ..)
  · intro u z;let V:=CounterCode.Stmt.Emitter.extend (CounterCode.Stmt.Emitter.extend v u.val) z.val
    exact quadratic_entry N.up.up a.up.up q.up.up p.up.up (last k).up (last (k+1)) V mem dst A Q P u z
      (by simpa only [V,Term.lifted] using ea) (by simpa only [V,Term.lifted] using eq)
      (by simpa only [V,Term.lifted] using d) (by simpa only [V,Term.lifted] using ix)
      (by simp only [V,Term.lifted,last_value]) (last_value ..)

def chosen (E : List (Poly n)):Option (Fin E.length × Fin n):=
  (selected E).bind (fun r=>(QuadraticVerifier.pivot (affinePart E[r.val])).map (fun p=>(r,p)))
theorem chosen_iff (E : List (Poly n)) (r : Fin E.length) (p : Fin n):chosen E=some (r,p) ↔
    selected E=some r ∧ QuadraticVerifier.pivot (affinePart E[r.val])=some p:=by
  unfold chosen;cases h:selected E with
  | none=>simp
  | some a=>
    by_cases eq:a=r
    · subst r;simp
    · simp [eq]

def childByte (E : List (Poly (n+1))) (q : Poly (n+1)) (j : ℕ):Bool:=
  (chosen E).elim false (fun x=>Tape.atCell (replace (affinePart E[x.1.val]) x.2 q) j)
theorem byte_iff (E : List (Poly (n+1))) (q : Poly (n+1)) (j : ℕ):childByte E q j=true ↔
    ∃r : Fin E.length,∃p : Fin (n+1),selected E=some r ∧ QuadraticVerifier.pivot (affinePart E[r.val])=some p ∧
      Tape.atCell (replace (affinePart E[r.val]) p q) j=true:=by
  constructor
  · intro h;unfold childByte at h;cases pick:chosen E with
    | none=>simp [pick] at h
    | some z=>obtain ⟨r,p⟩:=z;obtain ⟨hr,hp⟩:=(chosen_iff E r p).mp pick;exact ⟨r,p,hr,hp,by simpa only [pick,Option.elim_some] using h⟩
  · rintro ⟨r,p,hr,hp,h⟩;simp [childByte,(chosen_iff E r p).mpr ⟨hr,hp⟩,h]

def child (M S bank at_ j : Term k):Formula k:=
  let N:=M.plus (.constant 1)
  let r:=(last k).up;let p:=last (k+1);let a:=rowAt N.up.up bank.up.up r
  Formula.any S (Formula.any N.up (binary Bool.and (selectedRow N.up.up S.up.up bank.up.up r)
    (binary Bool.and (linearPivot N.up.up a p) (outputBit M.up.up a at_.up.up p j.up.up))))

theorem child_value (M S bank at_ j : Term k) (v : Fin k→ℕ) (mem : ℤ→Bool) (dst : ℕ)
    (E : List (Poly (n+1))) (q : Poly (n+1)) (g:Bank mem dst (bank.eval v) E)
    (record:Stored mem dst (at_.eval v) q) (dim:M.eval v=n) (size:S.eval v=E.length) (inside:j.eval v<polyCells n):
    (child M S bank at_ j).Yields v mem dst (childByte E q (j.eval v)):=by
  let N:=M.plus (.constant 1);have d:N.eval v=n+1:=by change M.eval v+1=n+1;rw [dim]
  let cond:=fun (r : Fin E.length) (p : Fin (n+1))=>decide (selected E=some r) &&
    (decide (QuadraticVerifier.pivot (affinePart E[r.val])=some p) && Tape.atCell (replace (affinePart E[r.val]) p q) (j.eval v))
  have charge (r : Fin E.length) (p : Fin (n+1)):
      let V:=CounterCode.Stmt.Emitter.extend (CounterCode.Stmt.Emitter.extend v r.val) p.val
      let a:=rowAt N.up.up bank.up.up (last k).up
      (binary Bool.and (selectedRow N.up.up S.up.up bank.up.up (last k).up)
        (binary Bool.and (linearPivot N.up.up a (last (k+1))) (outputBit M.up.up a at_.up.up (last (k+1)) j.up.up))).Yields V mem dst (cond r p):=by
    let V:=CounterCode.Stmt.Emitter.extend (CounterCode.Stmt.Emitter.extend v r.val) p.val
    let a:=rowAt N.up.up bank.up.up (last k).up
    have dd:N.up.up.eval V=n+1:=by simpa only [V,Term.lifted] using d
    have rr:(last k).up.eval V=r.val:=by simp only [V,Term.lifted,last_value]
    have pp:(last (k+1)).eval V=p.val:=last_value ..
    have rec_:Stored mem dst (a.eval V) E[r.val]:=by simpa only [a,row_value,V,Term.lifted,last_value,d] using g r
    have ctrl:=selected_value N.up.up S.up.up bank.up.up (last k).up V mem dst E r
      (by simpa only [V,Term.lifted] using g) dd (by simpa only [V,Term.lifted] using size) rr
    have pivot_:=linear_value N.up.up a (last (k+1)) V mem dst E[r.val] p rec_ dd pp
    have val_:=output_value M.up.up a at_.up.up (last (k+1)) j.up.up V mem dst E[r.val] q p rec_
      (by simpa only [V,Term.lifted] using record) (by simpa only [V,Term.lifted] using dim) pp (by simpa only [V,Term.lifted] using inside)
    rw [show j.up.up.eval V=j.eval v by simp only [V,Term.lifted]] at val_
    exact binary_results _ _ _ ctrl (binary_results _ _ _ pivot_ val_)
  have first:=bounded S _ v mem dst E.length (fun r=>decide (∃p,cond r p=true)) size (fun r=>
    bounded N.up _ (CounterCode.Stmt.Emitter.extend v r.val) mem dst (n+1) (cond r) (by simpa only [Term.lifted] using d) (charge r))
  refine ⟨first.1,first.2.trans ?_⟩;apply Bool.eq_iff_iff.mpr;simp [cond,byte_iff]

end Paper7.QuadraticVerifier.RankReduction.Physical
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.child_value

