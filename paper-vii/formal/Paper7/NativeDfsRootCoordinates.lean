import Paper7.NativeDfsFrozenFile
import Paper7.AlgebraPermissionJetRingOne
import Paper7.NativeDfsLeafRingFiles
/-! Embed every original truncated-polynomial coefficient of a root
entry in the unit coordinate of the integral extension power basis.
The original coefficient can be arbitrary, independently at every V. -/
noncomputable section
namespace Paper7.NativeDfsLeaf.RootWord
open FinitePrecision Polynomial MainReconstruction NativeFinite NativeBinary
open PermissionCoordinateInput PermissionJetRingRegisters PermissionCompanionPolynomial NativeMoment
open scoped Polynomial

def lift (f:TruncatedProbeMenu.Base[X]) (w ell:ℕ) {p:ℕ} (xs:ℕ→Word p):AlgebraWord f w ell:=
  takeJet ell (JetEntrances.representative (fun r:Fin ell=>((xs r.val).val:NativeWords.Word (AdjoinRoot f) w)))

theorem scalar (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (deg:f.natDegree=n+1)
    (w v:ℕ) (j:Fin (n+1)):coord (basis f hm deg) w (v:NativeWords.Word (AdjoinRoot f) w) j=if j.val=0 then (v:Word w) else 0:=by
  let K:=PermissionCoordinateAlgebra.coordinate (basis f hm deg) w j
  have one_:K 1=if j.val=0 then 1 else 0:=PermissionJetRingOne.one_coord f hm deg w j
  change K (v:NativeWords.Word (AdjoinRoot f) w)=_
  induction v with
  | zero=>simp
  | succ n ih=>rw [Nat.cast_succ,map_add,one_,ih];by_cases z:j.val=0 <;> simp [z]

theorem entry (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (deg:f.natDegree=n+1)
    (w ell:ℕ) {p:ℕ} (xs:ℕ→Word p) (r:Fin ell) (j:Fin (n+1)):
    array f hm deg (lift f w ell xs) r j=if j.val=0 then ((xs r).val:Word w) else 0:=by
  rw [component,lift,read_take,JetEntrances.represented,scalar]

theorem flatten (w ell e:ℕ) (val:ℕ→ℕ→Word w) (pos:0<e):
    xBlock w ell e val=blocks ell (fun i=>words w e (val i)):=by
  induction ell with
  | zero=>simp [xBlock,words,blocks]
  | succ ell ih=>
    have one (j:ℕ) (hj:j<e):val ((ell*e+j)/e) ((ell*e+j)%e)=val ell j:=by
      rw [Nat.mul_comm ell e,Nat.add_comm (e*ell) j,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt hj,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj]
    change (List.range ((ell+1)*e)).flatMap _=(List.range (ell+1)).flatMap _
    rw [Nat.succ_mul,List.range_add,List.flatMap_append,List.flatMap_map,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    apply congrArg₂ List.append ih
    apply List.flatMap_congr;intro j hj
    exact congrArg (encode w) (one j (List.mem_range.mp hj))

end Paper7.NativeDfsLeaf.RootWord
#print axioms Paper7.NativeDfsLeaf.RootWord.entry
