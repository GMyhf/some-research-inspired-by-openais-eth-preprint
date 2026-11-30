import Paper7.RegionDeploymentLocalCost
import Paper7.RegionDeploymentMeasured
import Paper7.RegionDeploymentBoot
/-! Starting with an empty predecessor file, compute all rows with their own
D2 rates in sequence. Every access has the original, full interface address. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Source
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped BigOperators

def priceSum (x:Source) (C:ℝ) (T:ℕ→ℕ):ℝ:=∑v∈Finset.range x.rows.length,((x.entries v:ℝ)*x.rowPrice C T v)

theorem priceSum_pos (x:Source) {C:ℝ} (hc:0≤C) (T:ℕ→ℕ):0≤x.priceSum C T:=by
  apply Finset.sum_nonneg;intro j _;exact mul_nonneg (Nat.cast_nonneg _) ((zero_le_one' ℝ).trans (x.price_one hc T j))

theorem positive_traversal (D:Decider) (d:Fin D.k):∃Z:Decider,∃o:Fin Z.k,∃A e c:ℕ,∃C:ℝ,0≤C ∧
    ∀(x:Source) (f:x.Values) (M J W:ℕ) (T:ℕ→ℕ),x.Ground f D d M J W T→0<x.total→
    let P:=A*(x.measure M J+1)^e
    ∃t:ℕ,(t:ℝ)≤(P:ℝ)*(1+x.priceSum C T) ∧ FileCall.Returns Z o
      (Fields.word x.boot.state) (Fields.word (bank (x.earlier f x.total))) t (P+c*W):=by
  obtain ⟨S,i,H,h,c,C,hC,step_⟩:=paid_step D d
  obtain ⟨Z,o,B,b,traverse⟩:=measured_iteration S i
  have poly:PolyBound (fun n=>B*(n+1)^b+116*(n+1)+44*(H*(n+1)^h)):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=poly;refine ⟨Z,o,A,e,16*c,C,hC,?_⟩;intro x f M J W T ground live
  let N:=x.measure M J;let L:=x.tapeLength;let F:=B*(L+1)^b;let R:=H*(N+1)^h;let P:=A*(N+1)^e
  let gain:=x.rowPrice C T;let Q:=116*(N+1)+28*R
  have LN:L≤N:=by change x.tapeLength≤x.tapeLength+NativeIntegerCRT.width x.limit+M+J+3;omega
  have bound:F≤B*(N+1)^b:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right LN 1) _)
  have budget:B*(N+1)^b+116*(N+1)+44*R≤P:=pay N
  have addFee:F+16*R≤P:=by omega
  have QP:Q≤P:=by dsimp only [Q];omega
  have LR:116*(L+1)≤116*(N+1):=by omega
  obtain ⟨t,ht,ret⟩:=traverse x.total (x.state f) L (R+c*W) (fun j=>(R:ℝ)*gain (x.vertex j))
    live (fun j _=>x.state_length f j) (step_ x f M J W T ground)
  have line (v:ℕ):((116*(L+1):ℕ):ℝ)+28*((R:ℝ)*gain v)≤(Q:ℝ)*gain v:=by
    have one:1≤gain v:=x.price_one hC T v
    have lead:((116*(L+1):ℕ):ℝ)≤((116*(N+1):ℕ):ℝ)*gain v:=
      (Nat.cast_le.mpr LR).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) one)
    apply (add_le_add_right lead _).trans_eq;unfold Q;push_cast;ring
  have group:(∑j∈Finset.range x.total,gain (x.vertex j))=x.priceSum C T:=x.sum_rows gain x.rows.length
  have priced:(∑j∈Finset.range x.total,(((116*(L+1):ℕ):ℝ)+28*((R:ℝ)*gain (x.vertex j))))≤(Q:ℝ)*x.priceSum C T:=by
    apply (Finset.sum_le_sum (g:=fun j=>(Q:ℝ)*gain (x.vertex j)) (fun j _=>line (x.vertex j))).trans_eq
    rw [←Finset.mul_sum,group]
  have finish:(t:ℝ)≤(P:ℝ)*(1+x.priceSum C T):=by
    apply ht.trans;rw [mul_add (P:ℝ) 1 (x.priceSum C T),mul_one]
    exact add_le_add (Nat.cast_le.mpr (show F≤P by omega))
      (priced.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr QP) (x.priceSum_pos hC T)))
  rw [x.boot_eq f live,x.final_state] at ret
  refine ⟨t,finish,space_mono ret ?_⟩
  change F+16*(R+c*W)≤P+16*c*W;rw [Nat.mul_add,Nat.mul_assoc 16 c W];omega

theorem complete_slot (x:Source) (f:x.Values) {v j:ℕ} (live:v<x.rows.length) (ok:j<x.entries v):
    fetched (x.keyAt v j) (x.earlier f x.total)=(f v j).file:=by
  let t:=x.offset v+j
  have lo:x.offset v≤t:=Nat.le_add_right ..
  have hi:t<x.offset (v+1):=Nat.add_lt_add_left ok _
  have vt:x.vertex t=v:=x.locate lo hi
  have jt:x.cursor t=j:=by rw [cursor,vt];exact Nat.add_sub_cancel_left ..
  have before:t<x.total:=hi.trans_le (x.strict_offset.monotone live)
  have read_:=x.stored f le_rfl before;unfold slot_ at read_;rw [vt,jt] at read_;exact read_

theorem complete_interface (x:Source) (f:x.Values) (q:Key x.limit) (live:q.vertex<x.rows.length)
    (fit:q.ports.length=(x.region q.vertex).ports):fetched q (x.earlier f x.total)=x.expected f q:=by
  let j:=number q.ports;have b:=recover q.ports
  have h:j<x.entries q.vertex:=by change j<2^(x.region q.vertex).ports;rw [←fit];exact b.1
  have key:x.keyAt q.vertex j=q:=by
    cases q with
    | mk v ports valid room=>
      have name:v%2^x.limit=v:=Nat.mod_eq_of_lt valid
      have word:MaskFile.mask (x.region v).ports j=ports:=by rw [←fit];exact b.2
      unfold keyAt;congr
  have ans:=x.complete_slot f live h;rw [key] at ans;exact ans

end Paper7.RegionHierarchy.Deployment.Source
#print axioms Paper7.RegionHierarchy.Deployment.Source.positive_traversal
#print axioms Paper7.RegionHierarchy.Deployment.Source.complete_interface
