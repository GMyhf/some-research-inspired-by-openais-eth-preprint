import Paper7.RegionDeploymentTraversal
import Paper7.NativeDfsFiniteDispatch
/-! One ordinary finite-control program for the complete original region
file. The empty list is an actual machine branch and produces the empty
standard file. The local program is the only client-specific fixed machine. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Source
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.Routines NativeDfsLeaf
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem original_le (x:Source) (M J:ℕ):x.original.length≤x.measure M J:=by
  have h:x.original.length≤x.limit:=by unfold limit;omega
  change _≤20*(x.limit+1)+x.total*slotWidth x.limit+NativeIntegerCRT.width x.limit+M+J+3;omega

theorem bare_table (D:Decider) (d:Fin D.k):∃Z:Decider,∃o:Fin Z.k,∃A e c:ℕ,∃C:ℝ,0≤C ∧
    ∀(x:Source) (f:x.Values) (M J W:ℕ) (T:ℕ→ℕ),x.Ground f D d M J W T→
    let P:=A*(x.measure M J+1)^e
    ∃t:ℕ,(t:ℝ)≤(P:ℝ)*(1+x.priceSum C T) ∧ FileCall.Returns Z o
      (Fields.word x.original) (Fields.word (bank (x.earlier f x.total))) t (P+c*W):=by
  obtain ⟨S,i,A,e,c,C,hC,solve⟩:=positive_traversal D d
  obtain ⟨E,i₀,B,b,blank⟩:=(constant (fun x:Source=>x.boot.state) []).computes
  let active:Routine:=⟨S,i⟩;let empty:Routine:=⟨E,i₀⟩
  obtain ⟨pick,H,h,branch⟩:=marked active empty
  obtain ⟨Z,o,F,q,send⟩:=forward boot_file pick.device pick.out
  obtain ⟨K,k,length_⟩:=begun.size_bound
  let sz:=fun n:ℕ=>K*(n+1)^k
  let common:=fun n:ℕ=>A*(n+1)^e+B*(sz n+1)^b
  let tagged:=fun n:ℕ=>H*(sz n+1)^h
  let front:=fun n:ℕ=>F*(n+1)^q
  have poly:PolyBound (fun n=>front n+1+tagged n+common n):=by
    dsimp only [front,tagged,common,sz]
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨G,g,pay⟩:=poly;refine ⟨Z,o,G,g,c,C,hC,?_⟩;intro x f M J W T ground
  let N:=x.measure M J;let P:=G*(N+1)^g;let R:=1+x.priceSum C T
  let out:=bank (x.earlier f x.total);let before:=x.boot.state
  have orig:x.original.length≤N:=x.original_le M J
  have inner:before.length≤sz N:=(length_ x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right orig 1) _))
  have cut:front N+1+tagged N+common N≤P:=pay N
  have R1:1≤R:=le_add_of_nonneg_right (x.priceSum_pos hC T)
  have both:∃t:ℕ,(t:ℝ)≤(common N:ℝ)*R ∧
      (if decide (x.rows.length=0) then empty else active).takes before out t (common N+c*W):=by
    by_cases zero:x.rows.length=0
    · rw [if_pos (decide_eq_true zero)]
      have output:out=[]:=by change bank (x.earlier f x.total)=[];rw [x.total_zero.mpr zero];rfl
      obtain ⟨t,ht,ret⟩:=blank x
      have bound:B*(before.length+1)^b≤common N:=(Nat.mul_le_mul_left B (Nat.pow_le_pow_left (Nat.add_le_add_right inner 1) _)).trans (Nat.le_add_left ..)
      rw [output];exact ⟨t,(Nat.cast_le.mpr (ht.trans bound)).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) R1),
        space_mono ret (bound.trans (Nat.le_add_right ..))⟩
    · rw [if_neg (by simpa only [decide_eq_true_eq] using zero)]
      obtain ⟨t,ht,ret⟩:=solve x f M J W T ground (Nat.pos_of_ne_zero (fun e=>zero (x.total_zero.mp e)))
      have cap:A*(N+1)^e≤common N:=Nat.le_add_right ..
      exact ⟨t,ht.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cap) ((zero_le_one' ℝ).trans R1)),
        space_mono ret (Nat.add_le_add_right cap _)⟩
  obtain ⟨t,ht,r⟩:=both
  obtain ⟨u,hu,returned⟩:=branch (decide (x.rows.length=0)) before out t (common N+c*W) r
  obtain ⟨z,hz,done_⟩:=send x (Fields.word out) u _ returned
  let p:=F*(x.original.length+1)^q;let s:=H*(before.length+1)^h
  have pFit:p≤front N:=Nat.mul_le_mul_left F (Nat.pow_le_pow_left (Nat.add_le_add_right orig 1) q)
  have sFit:s≤tagged N:=Nat.mul_le_mul_left H (Nat.pow_le_pow_left (Nat.add_le_add_right inner 1) h)
  change u≤s+t at hu;change z≤p+1+u at hz
  have price:p+1+s+common N≤P:=by omega
  have total:(z:ℝ)≤((p+1+s:ℕ):ℝ)+(t:ℝ):=by exact_mod_cast (show z≤p+1+s+t by omega)
  have a:((p+1+s:ℕ):ℝ)≤((p+1+s:ℕ):ℝ)*R:=le_mul_of_one_le_right (Nat.cast_nonneg _) R1
  refine ⟨z,?_,space_mono done_ (by change max p (s+(common N+c*W))≤P+c*W;omega)⟩
  apply total.trans;apply (add_le_add a ht).trans
  rw [←add_mul];apply mul_le_mul_of_nonneg_right _ ((zero_le_one' ℝ).trans R1);exact_mod_cast price

end Paper7.RegionHierarchy.Deployment.Source
#print axioms Paper7.RegionHierarchy.Deployment.Source.bare_table
