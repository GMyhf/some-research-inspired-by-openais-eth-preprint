import Paper7.NativeDfsLagrangeProgram
import Paper7.NativeDfsRingDecode
import Paper7.NativeJetArrayFile

/-! The fixed Boolean-row program returns all requested coefficients
of the actual sampled polynomial in the iterated finite quotient. -/
noncomputable section
namespace Paper7.NativeDfsLagrange
open NativeBinary FinitePrecision NativeDfsRing WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
open PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial NativeFamilyGuard Polynomial Finset
open scoped Polynomial BigOperators

theorem all_units {R:Type} [CommRing R] {J:Type} (s:Finset J) (g:J→R)
    (units:∀i∈s,IsUnit (g i)):IsUnit (∏i∈s,g i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert i s hi ih=>
    rw [prod_insert hi];exact (units _ (mem_insert_self ..)).mul (ih (fun j hj=>units j (mem_insert_of_mem hj)))

theorem denominator_unit {R:Type} [CommRing R] (x:ℕ→R) (N:ℕ) (i:Fin N)
    (sep:NativeProbes.Separated (fun j:Fin N=>x j.val)):IsUnit (denom x i.val N):=by
  rw [(nodal x i).2,NativeProbes.den]
  exact all_units _ _ (fun j hj=>sep i j (Ne.symm (mem_erase.mp hj).1))

def doneT (N d:Term k):Term k:=atT N d N (.constant 0) (.constant 0)
def kernel (N d w ell e t b:Term k):Family k:=lower (program N d) w ell e t b (doneT N d)

theorem results (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (deg:f.natDegree=n+1)
    [Fact (Irreducible (f.map PermissionCoordinateUnramified.red))]
    (nt dt w ell e t b:Term h) (v:Fin h→ℕ) (size_:e.eval v=n+1)
    (hn:0<nt.eval v) (hw:0<w.eval v) (hl:0<ell.eval v) (x y:ℕ→AlgebraWord f (w.eval v) (ell.eval v))
    (sep:NativeProbes.Separated (fun j:Fin (nt.eval v)=>x j.val)) (m:ℤ→Bool)
    (tf:t.eval v+w.eval v*((n+1)*(n+1)*(n+1))≤b.eval v)
    (tab:tableHolds m (n+1) (t.eval v) (table (n:=n) f (w.eval v)))
    (input:State f hm deg (w.eval v) (ell.eval v) (b.eval v) (base (nt.eval v)) m
      (model (n+1) (w.eval v) (ell.eval v) (nt.eval v) (dt.eval v) x y)):
    let N:=nt.eval v;let d:=dt.eval v;let S:=NativeJetStore.size (w.eval v) (ell.eval v) (n+1)
    let out:=rows 0 m ((kernel nt dt w ell e t b).rows v)
    (∀z:ℕ,z<b.eval v → out z=m z) ∧ ∀j<d,rep f hm deg out (place S (b.eval v) (addr N d (N-1) (N+1) (j+1)))
      ((NativeProbes.interpolate (fun i:Fin N=>x i.val) (fun i=>y i.val)).coeff j):=by
  let N:=nt.eval v;let d:=dt.eval v;let W:=w.eval v;let L:=ell.eval v
  let F:=program nt dt;let a:=doneT nt dt;let B:=(ceiling F a).eval v
  let model_:=model (n+1) W L N d x y
  obtain ⟨s,ss,se⟩:=extend_state f hm deg W L (b.eval v) B (base N) m model_ input
  have sem:=computed (n+1) W L nt dt v x y s ss
  have act:=lowered f hm deg F w ell e t b a v size_ s m tf tab se
  refine ⟨act.1,?_⟩;intro j hj
  have cut:a.eval v=addr N d N 0 0:=by rw [show a=atT nt dt nt (.constant 0) (.constant 0) from rfl,location];rfl
  have above:a.eval v<B:=by change a.eval v<_+(a.eval v+1);omega
  have in_:addr N d (N-1) (N+1) (j+1)<addr N d N 0 0:=prior_point (by omega) (by omega) (by omega)
  let q:=addr N d (N-1) (N+1) (j+1)
  have room:q<B:=in_.trans (cut ▸ above)
  have eq:model_ q=(NativeProbes.interpolate (fun i:Fin N=>x i.val) (fun i=>y i.val)).coeff j:=by
    rw [show model_ q=entry (n+1) W L N x y (N-1) (N+1) (j+1) from cell _ _ _ _ _ _ _ _ _ _ (by omega) (by omega)]
    rw [entry,if_pos rfl,if_neg (by omega:j+1≠0),show N-1+1=N from by omega,Nat.add_sub_cancel,←final_coeff]
    apply sum_congr rfl;intro i hi
    rw [actual_inverse f hm deg hw hl _ (denominator_unit x N ⟨i,mem_range.mp hi⟩ sep)]
  have word_:=act.2 q room
  rw [(sem q in_).trans eq] at word_
  exact word_
end Paper7.NativeDfsLagrange
#print axioms Paper7.NativeDfsLagrange.results
