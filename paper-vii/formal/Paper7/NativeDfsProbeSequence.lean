import Paper7.NativeDfsProbeFill
import Paper7.FinitePrecisionNativeProbes
import Paper7.NativeDfsRingExpression

/-! The point sequence begins with the two arithmetic constants and
then the samples in increasing index order. Registers are generated
from their public index even when a previous call dirtied the bank. -/
noncomputable section
namespace Paper7.NativeDfsProbe
open NativeBinary FinitePrecision WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
open PermissionJetRingRegisters PermissionJetProductCell PermissionModulusUnitDifference PermissionModulusPoints
open PermissionModulusLift Polynomial CircuitLanguages.Preparation NativeDfsRing
open scoped Polynomial BigOperators

def node (f:TruncatedProbeMenu.Base[X]) (e w ell j:ℕ):AlgebraWord f w ell:=
  sample f e w ell ⟨j%2^e,Nat.mod_lt _ (Nat.two_pow_pos _)⟩
def label (j:ℕ):ℕ:=if j=1 then 1 else j-2

theorem small_nodes (f:TruncatedProbeMenu.Base[X]) (n w ell:ℕ):
    node f (n+1) w ell 0=0 ∧ node f (n+1) w ell 1=1:=by
  have gt:1<2^(n+1):=Nat.one_lt_two_pow (by omega)
  have p0:poly (n+1) 0=0:=by simp [poly,scalar]
  have p1:poly (n+1) 1=1:=by
    classical
    rw [poly,Finset.sum_eq_single (0:Fin (n+1))]
    · simp [scalar]
    · intro i _ hn
      have nz:i.val≠0:=fun eq=>hn (Fin.ext eq)
      have bit_:(1:ℕ).testBit i.val=false:=Bool.eq_false_iff.mpr (fun pos=>nz (Nat.testBit_one_eq_true_iff_self_eq_zero.mp pos))
      simp [bit_,scalar]
    · simp
  simp only [node,Nat.zero_mod,Nat.mod_eq_of_lt gt,PermissionModulusUnitDifference.sample,point,p0,p1,map_zero,map_one,and_self]

theorem separated (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (deg:f.natDegree=n+1)
    [Fact (Irreducible (f.map PermissionCoordinateUnramified.red))] (w ell N:ℕ) (hw:0<w) (hl:0<ell) (room:N≤2^(n+1)):
    NativeProbes.Separated (fun j:Fin N=>node f (n+1) w ell j.val):=by
  intro i j hij
  apply (PermissionModulusUnitDifference.regular f hm n deg hw hl _ _ ?_).2
  intro eq
  have val:=congrArg Fin.val eq
  apply hij;apply Fin.ext
  change i.val%2^(n+1)=j.val%2^(n+1) at val
  simpa only [Nat.mod_eq_of_lt (i.isLt.trans_le room),Nat.mod_eq_of_lt (j.isLt.trans_le room)] using val

theorem sequential (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (deg:f.natDegree=n+1)
    (w ell b K:ℕ) (m:ℤ→Bool) (code_:ℕ→List Row) (val_:ℕ→AlgebraWord f w ell)
    (act:∀i<K,∀m':ℤ→Bool,let d:=place (NativeJetStore.size w ell (n+1)) b i;let u:=rows 0 m' (code_ i)
      (∀j:ℕ,j<d → u j=m' j) ∧ rep f hm deg u d (val_ i)):
    let u:=rows 0 m ((List.range K).flatMap code_)
    (∀j:ℕ,j<b → u j=m j) ∧ State f hm deg w ell b K u val_:=by
  let S:=NativeJetStore.size w ell (n+1)
  induction K with
  | zero=>exact ⟨fun _ _=>rfl,fun _ h=>by omega⟩
  | succ k ih=>
    let a:=place S b k;let prior:=rows 0 m ((List.range k).flatMap code_)
    have earlier:=ih (fun i hi=>act i (by omega))
    have last_:=act k (Nat.lt_succ_self _) prior
    dsimp only;rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,rows_append]
    refine ⟨fun j hj=>(last_.1 j (hj.trans_le (Nat.le_add_right ..))).trans (earlier.1 j hj),?_⟩
    intro i hi;rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with prev_ | rfl
    · exact unchanged f hm deg _ last_.1 (inside S b i k prev_) (earlier.2 i prev_)
    · exact last_.2

def probes (N w ell e b:Term k):Family k:=
  let i:=ResidueSlices.index k;let d:=placeT (NativeJetStore.sizeT w.up ell.up e.up) b.up i
  let cap:=d.plus (NativeJetStore.sizeT w.up ell.up e.up)
  .each (offset N 2) (.branch i (.constant 1) (stage w.up ell.up e.up (.constant 1) d cap)
    (stage w.up ell.up e.up (i.minus (.constant 2)) d cap))

theorem probed (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (deg:f.natDegree=n+1)
    (N w ell e b:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (dimension:e.eval v=n+1) (room:N.eval v≤2^(n+1)):
    let W:=w.eval v;let L:=ell.eval v;let u:=rows 0 m ((probes N w ell e b).rows v)
    (∀j:ℕ,j<b.eval v → u j=m j) ∧ State f hm deg W L (b.eval v) (N.eval v+2) u (fun j=>node f (n+1) W L (label j)):=by
  let ix:=ResidueSlices.index k;let S:=NativeJetStore.sizeT w.up ell.up e.up
  let d:=placeT S b.up ix;let cap:=d.plus S
  let F:=Family.branch ix (.constant 1) (stage w.up ell.up e.up (.constant 1) d cap) (stage w.up ell.up e.up (ix.minus (.constant 2)) d cap)
  let W:=w.eval v;let L:=ell.eval v;let B:=b.eval v;let S':=NativeJetStore.size W L (n+1)
  change _ ∧ _;have code_:(probes N w ell e b).rows v=(List.range (N.eval v+2)).flatMap (fun j=>F.rows (extend v j)):=rfl
  rw [code_];apply sequential
  intro j hj m';let t:=extend v j
  have ix_:ix.eval t=j:=by simp only [ix,t,ResidueSlices.index,Term.eval,extend,Fin.lastCases_last]
  have dim:e.up.eval t=n+1:=(Term.lifted ..).trans dimension
  have ww:w.up.eval t=W:=Term.lifted ..
  have ll:ell.up.eval t=L:=Term.lifted ..
  have len:S.eval t=S':=by simp only [S,NativeJetStore.sizeT,Term.times_value,ww,ll,dim];rfl
  have dst:d.eval t=place S' B j:=by rw [show d=placeT S b.up ix from rfl,placeT,place];change b.up.eval t+(S.times ix).eval t=_;rw [Term.lifted,Term.times_value,len,ix_]
  have inside_:d.eval t+NativeJetStore.size (w.up.eval t) (ell.up.eval t) (n+1)≤cap.eval t+1:=by
    change d.eval t+_≤d.eval t+S.eval t+1;rw [len,ww,ll];exact Nat.le_succ _
  have gt:1<2^(n+1):=Nat.one_lt_two_pow (by omega)
  have bound:label j<2^(n+1):=by unfold label;split <;>omega
  let a:Fin (2^(n+1)):=⟨label j,bound⟩
  have go (num:Term (k+1)) (same:num.eval t=label j):
      (∀u:ℕ,u<place S' B j → rows 0 m' ((stage w.up ell.up e.up num d cap).rows t) u=m' u) ∧
        rep f hm deg (rows 0 m' ((stage w.up ell.up e.up num d cap).rows t)) (place S' B j) (node f (n+1) W L (label j)):=by
    have val_:=filled f hm deg w.up ell.up e.up num d cap t m' a dim same inside_
    have before_:d.eval t≤cap.eval t:=Nat.le_add_right ..
    apply And.intro (fun u hu=>val_.1 u ((hu.trans_le (dst ▸ before_)).le) (Or.inl (dst ▸ hu)))
    have eq:node f (n+1) W L (label j)=sample f (n+1) W L a:=by simp only [node,Nat.mod_eq_of_lt bound];rfl
    rw [eq,←dst]
    exact (congrArg₂ (fun W L=>rep f hm deg (rows 0 m' ((stage w.up ell.up e.up num d cap).rows t)) (d.eval t) (PermissionModulusUnitDifference.sample f (n+1) W L a)) ww ll) ▸ val_.2
  by_cases h:j=1
  · have eq:ix.eval t=(Term.constant 1).eval t:=ix_.trans h
    have rule:F.rows t=(stage w.up ell.up e.up (.constant 1) d cap).rows t:=by simp only [F,Family.rows,if_pos eq]
    dsimp only;rw [show F.rows (extend v j)=_ from rule]
    exact go (.constant 1) (by change 1=label j;rw [label,if_pos h])
  · have eq:ix.eval t≠(Term.constant 1).eval t:=fun yes=>h (ix_.symm.trans yes)
    have rule:F.rows t=(stage w.up ell.up e.up (ix.minus (.constant 2)) d cap).rows t:=by simp only [F,Family.rows,if_neg eq]
    dsimp only;rw [show F.rows (extend v j)=_ from rule]
    apply go (ix.minus (.constant 2));rw [label,if_neg h];exact congrArg (·-2) ix_
end Paper7.NativeDfsProbe
#print axioms Paper7.NativeDfsProbe.probed
