import Paper7.NativeModeWeightedCount
import Paper7.FinitePrecisionSelectedRecurrence

/-! Count the original typed addresses in the finite recurrence. A
packet and tile have at most one target group, so no group factor is
charged for an absent destination. -/
noncomputable section
namespace Paper7.NativeModeCount
open ModeLabels SelectedRows SelectedPacket NativePacketSum SelectedRecurrence
open scoped BigOperators

abbrev Color (s:Symbols B G) (d:ℕ):=(g:Fin G)×(p:Fin B)×{r:Tile d // Crossing s p g r}
abbrev PrintedMenu (s:Symbols B G) (d n M:ℕ):={β:Pick (Modes s d n) M //
  totalDegreeOf β≤M ∧ SelectedRecurrence.weight s (fromPick s β)<n+1}

theorem color_count (s:Symbols B G) (d:ℕ):Fintype.card (Color s d)≤B*2^(d+1):=by
  let loc (c:Color s d):Fin B×Tile d:=(c.2.1,c.2.2.val)
  have inj:Function.Injective loc:=by
    rintro ⟨g,p,r,h⟩ ⟨g',p',r',h'⟩ eq_
    obtain ⟨rfl,rfl⟩:p=p' ∧ r=r':=⟨congrArg Prod.fst eq_,congrArg Prod.snd eq_⟩
    have eqg:g=g':=h.2.symm.trans h'.2
    subst g';rfl
  simpa only [Fintype.card_prod,Fintype.card_fin] using Fintype.card_le_of_injective loc inj

def exponent (s:Symbols B G) (β:Address s d n) (c:Color s d) (j:Fin n):ℕ:=
  β c.2.1 c.1 (c.2.2,j)

theorem weight_eq (s:Symbols B G) (β:Address s d n):
    SelectedRecurrence.weight s β=∑c:Color s d,∑j:Fin n,(j.val+1)*exponent s β c j:=by
  simp only [SelectedRecurrence.weight,localWeight,ModeChoices.weight,Fintype.sum_sigma,
    Fintype.sum_prod_type,exponent,Nat.mul_comm]

theorem exponent_le (s:Symbols B G) (β:Address s d n) (c:Color s d) (j:Fin n):
    exponent s β c j≤SelectedRecurrence.weight s β:=by
  rw [weight_eq]
  calc
    _≤(j.val+1)*exponent s β c j:=by rw [Nat.add_mul,Nat.one_mul];omega
    _≤∑b:Fin n,(b.val+1)*exponent s β c b:=Finset.single_le_sum
      (f:=fun b:Fin n=>(b.val+1)*exponent s β c b) (fun _ _=>Nat.zero_le _) (Finset.mem_univ j)
    _≤_:=Finset.single_le_sum
      (f:=fun c:Color s d=>∑b:Fin n,(b.val+1)*exponent s β c b) (fun _ _=>Nat.zero_le _) (Finset.mem_univ c)

def encoded (s:Symbols B G) (β:PrintedMenu s d n M):Menu (Fintype.card (Color s d)) n n:=by
  let E:=Fintype.equivFin (Color s d)
  let native:=fromPick s β.val
  let addr:Rect (Fintype.card (Color s d)) n n:=fun c j=>
    ⟨exponent s native (E.symm c) j,lt_of_le_of_lt (exponent_le ..) β.property.2⟩
  refine ⟨addr,?_⟩
  change (∑c,∑j:Fin n,(j.val+1)*exponent s native (E.symm c) j)≤n
  rw [Equiv.sum_comp E.symm (fun c=>∑j:Fin n,(j.val+1)*exponent s native c j),←weight_eq]
  exact Nat.le_of_lt_succ β.property.2

theorem encoded_injective (s:Symbols B G) (d n M:ℕ):Function.Injective (encoded (d:=d) (n:=n) (M:=M) s):=by
  intro β γ eq_
  apply Subtype.ext;funext b;rcases b with ⟨p,g⟩
  apply Subtype.ext;ext u;rcases u with ⟨r,j⟩
  let c:Color s d:=⟨g,p,r⟩
  let E:=Fintype.equivFin (Color s d)
  have out:=congrArg (fun a:Menu (Fintype.card (Color s d)) n n=>(a.val (E c) j).val) eq_
  change exponent s (fromPick s β.val) (E.symm (E c)) j=exponent s (fromPick s γ.val) (E.symm (E c)) j at out
  simpa only [Equiv.symm_apply_apply] using out

theorem original_count (b:ℝ) (pos:0<b) (s:Symbols B G) (d n M:ℕ):
    (Fintype.card (PrintedMenu s d n M):ℝ)≤Real.exp (b*n+2*(B*2^(d+1):ℕ)/b):=by
  have one:=Fintype.card_le_of_injective _ (encoded_injective s d n M)
  apply (show (Fintype.card (PrintedMenu s d n M):ℝ)≤Fintype.card (Menu (Fintype.card (Color s d)) n n) by exact_mod_cast one).trans
  apply (full_count b pos ..).trans;apply Real.exp_le_exp.mpr
  exact add_le_add_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast color_count s d) (by norm_num)) pos.le) _

end Paper7.NativeModeCount
#print axioms Paper7.NativeModeCount.original_count
