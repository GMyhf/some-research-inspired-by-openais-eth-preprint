import Paper7.FinitePrecisionMarkerReturns
import Paper7.AlgebraForcedHost

/-! Independent signed ordinary unary clauses. This network has one
clause, one free variable and one two-port subdivision per unit. The
marker packet pairing is an actual bijection onto their ports. -/

namespace Paper7.MarkerHost

open MarkerBatch MarkerGeometry NativeNetwork SourceHost Finset
open scoped BigOperators

variable {R U:Type} [CommRing R] [Fintype U] {K a:ℕ}

noncomputable def signed (R:Type) [CommRing R] (pol:U→Bool) : Net R where
  E:=U×Bool
  V:=U×Bool
  W:=U
  eFinite:=inferInstance
  vFinite:=inferInstance
  wFinite:=inferInstance
  left:=id
  right:=Prod.fst
  lval v x:=if v.2 then (if x v=pol v.1 then 1 else 0) else 1
  rval u x:=if x (u,false)=x (u,true) then 1 else 0
  llocal v x y h:=by rw [h v rfl]
  rlocal u x y h:=by rw [h (u,false) rfl,h (u,true) rfl]

theorem signed_value (pol:U→Bool) : contraction (signed R pol)=1 := by
  classical
  letI : DecidableEq (U×Bool):=fun _ _=>Classical.propDecidable _
  let z:U×Bool→Bool:=fun v=>pol v.1
  unfold contraction
  change (∑x:U×Bool→Bool,(∏v,(signed R pol).lval v x)*∏v,(signed R pol).rval v x)=1
  rw [sum_eq_single z]
  · simp [signed,z]
  · intro x _ ne
    obtain ⟨v,hv⟩:∃v:U×Bool,x v≠pol v.1:=Classical.not_forall.mp fun h=>ne (funext h)
    rcases v with ⟨u,b⟩
    by_cases h:x (u,true)=pol u
    · cases b
      · have fail:x (u,false)≠x (u,true):=fun e=>hv (e.trans h)
        have zz:(∏w,(signed R pol).rval w x)=0:=prod_eq_zero (mem_univ u) (by simp [signed,fail])
        rw [zz,mul_zero]
      · exact (hv h).elim
    · have zz:(∏w,(signed R pol).lval w x)=0:=prod_eq_zero (mem_univ (u,true)) (by simp [signed,h])
      rw [zz,zero_mul]
  · simp

abbrev Clause (x:Fin (2^a)) (b:Vec a) := {g:Pkt a // ell (encode x) b g=0}
abbrev Units (K a:ℕ) := Fin K × (x:Fin (2^a)) × (b:Vec a) × Clause x b

def polarity (c:Units K a) : Bool := decide (sign c.2.2.2.val=1)

noncomputable def markedNet (R:Type) [CommRing R] (K a:ℕ) := signed R (polarity (K:=K) (a:=a))

noncomputable def host (N:Net R) (K a:ℕ) := disjoint N (markedNet R K a)

theorem host_count (N:Net R) (K a:ℕ) : contraction (host N K a)=contraction N := by
  rw [host,disjoint_value,markedNet,signed_value,mul_one]

def port (k:Fin K) (x:Fin (2^a)) (v:Batch a) : Units K a × Bool :=
  (⟨k,x,v.1,⟨component (encode x) v.1 v.2,component_is_clause ..⟩⟩,decide (ell (encode x) v.1 v.2=0))

def fromPort (h:Units K a × Bool) : Fin K × Fin (2^a) × Batch a :=
  let c:=h.1
  let p:=c.2.2.2.val
  (c.1,c.2.1,c.2.2.1,if h.2 then p else p+u (encode c.2.1))

theorem port_bijective : Function.Bijective (fun z:Fin K × Fin (2^a) × Batch a=>port z.1 z.2.1 z.2.2) := by
  let inv:=fromPort (K:=K) (a:=a)
  have left:Function.LeftInverse inv (fun z:Fin K × Fin (2^a) × Batch a=>port z.1 z.2.1 z.2.2) := by
    rintro ⟨k,x,b,p⟩
    by_cases h:ell (encode x) b p=0 <;> simp [inv,fromPort,port,component,h,columns_equal]
  have right:Function.RightInverse inv (fun z:Fin K × Fin (2^a) × Batch a=>port z.1 z.2.1 z.2.2) := by
    rintro ⟨⟨k,x,b,⟨p,hp⟩⟩,c⟩
    cases c <;> simp [inv,fromPort,port,component,ell_own,hp,columns_equal]
  exact ⟨left.injective,right.surjective⟩

theorem same_column (k:Fin K) (x:Fin (2^a)) (b:Vec a) (p:Pkt a) :
    (port k x (b,p+u (encode x))).1=(port k x (b,p)).1 := by
  simp [port,paired_component]

theorem end_toggle (k:Fin K) (x:Fin (2^a)) (b:Vec a) (p:Pkt a) :
    (port k x (b,p+u (encode x))).2=(!(port k x (b,p)).2) := by
  rcases bit_cases (ell (encode x) b p) with h|h <;> simp only [port,ell_own,h] <;> decide

theorem pins_polarity (k:Fin K) (x:Fin (2^a)) (b:Vec a) (p:Pkt a) (clause:ell (encode x) b p=0) :
    bval (polarity (port k x (b,p)).1)=sign p := by
  simp only [polarity,port,component,if_pos clause]
  rcases bit_cases (sign p) with h|h <;> rw [h] <;> decide

#print axioms host_count
#print axioms port_bijective

end Paper7.MarkerHost
