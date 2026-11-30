import Paper7.AlgebraCountPredicates
import Paper7.AlgebraDistributedBit

/-! G4 binary selector, two shared independent witnesses below the
selected pins, and a free prefix of the additional witness word. -/

namespace Paper7.CountCNF

open BooleanExpressions DistributedBit
open scoped BigOperators

abbrev Pin (r P : ℕ) := Bool×Fin r×Fin P
abbrev Witness (W P S : ℕ) := Fin W ⊕ ((Bool×Fin P) ⊕ Fin S)
abbrev Port (r W P S : ℕ) := Pin r P ⊕ Witness W P S

def selectTag {r W : ℕ} (hW : r≤2^W) (i : Fin r) : Fin (2^W) := ⟨i.val,i.isLt.trans_le hW⟩

@[ext] structure ModelData (W P S : ℕ) where
  tag : Fin (2^W)
  left : Fin (2^P)
  right : Fin (2^P)
  filler : Fin S→Bool

noncomputable def interpretation (W P S : ℕ) : (Witness W P S→Bool) ≃ ModelData W P S where
  toFun w := ⟨(numeral W).symm (fun k => w (.inl k)),(numeral P).symm (fun k => w (.inr (.inl (false,k)))),
    (numeral P).symm (fun k => w (.inr (.inl (true,k)))),fun k => w (.inr (.inr k))⟩
  invFun z := Sum.elim ((numeral W) z.tag) (Sum.elim (fun bk => (numeral P) (if bk.1 then z.right else z.left) bk.2) z.filler)
  left_inv w := by
    funext x; rcases x with k|⟨b,k⟩|k
    · simp
    · cases b <;> simp
    · rfl
  right_inv z := by cases z; simp

def Accepted {r W P S : ℕ} (s : Fin r→ℕ) (u v : Words r P) (z : ModelData W P S) :=
  ∃i : Fin r,z.tag.val=i.val ∧ z.left.val<(u i).val ∧ z.right.val<(v i).val ∧
    ∀ a : Fin S,s i ≤ a.val → z.filler a=false

def putPrefix {S a : ℕ} (f : Fin a→Bool) (i : Fin S) := if h : i.val<a then f ⟨i.val,h⟩ else false

private def payload {r W P S : ℕ} (s : Fin r→ℕ) (hW : r≤2^W) (u v : Words r P)
    (z : (i : Fin r) × (Fin (u i).val × Fin (v i).val × (Fin (s i)→Bool))) : ModelData W P S :=
  ⟨selectTag hW z.1,⟨z.2.1.val,z.2.1.isLt.trans (u z.1).isLt⟩,
    ⟨z.2.2.1.val,z.2.2.1.isLt.trans (v z.1).isLt⟩,putPrefix z.2.2.2⟩

noncomputable def acceptedEquiv {r W P S : ℕ} (s : Fin r→ℕ) (hW : r≤2^W) (hs : ∀i,s i≤S)
    (u v : Words r P) : ((i : Fin r) × (Fin (u i).val × Fin (v i).val × (Fin (s i)→Bool))) ≃
      {z : ModelData W P S // Accepted s u v z} := by
  let F (z : (i : Fin r) × (Fin (u i).val × Fin (v i).val × (Fin (s i)→Bool))) :
      {z : ModelData W P S // Accepted s u v z} :=
    ⟨payload s hW u v z,z.1,rfl,z.2.1.isLt,z.2.2.1.isLt,fun j hj => dif_neg (Nat.not_lt.mpr hj)⟩
  apply Equiv.ofBijective F
  constructor
  · rintro ⟨i,a,b,f⟩ ⟨i',a',b',f'⟩ hh
    have ht : i.val=i'.val := congrArg (fun z => z.val.tag.val) hh
    obtain rfl := Fin.ext ht
    have ha : a=a' := Fin.ext (congrArg (fun z => z.val.left.val) hh)
    have hb : b=b' := Fin.ext (congrArg (fun z => z.val.right.val) hh)
    have hf : f=f' := by
      funext k
      let k' : Fin S := ⟨k.val,k.isLt.trans_le (hs i)⟩
      have hk := congrArg (fun z => z.val.filler k') hh
      change putPrefix f k'=putPrefix f' k' at hk
      simpa [putPrefix,k',k.isLt] using hk
    rw [ha,hb,hf]
  · rintro ⟨z,hz⟩
    obtain ⟨i,hi,ha,hb,hf⟩ := hz
    let f (k : Fin (s i)) := z.filler ⟨k.val,k.isLt.trans_le (hs i)⟩
    refine ⟨⟨i,⟨z.left.val,ha⟩,⟨z.right.val,hb⟩,f⟩,?_⟩
    apply Subtype.ext
    apply ModelData.ext
    · exact Fin.ext hi.symm
    · rfl
    · rfl
    · funext k
      change putPrefix f k=z.filler k
      by_cases h : k.val<s i
      · simp [putPrefix,h,f]
      · simpa [putPrefix,h] using (hf k (Nat.le_of_not_gt h)).symm

theorem accepted_count {r W P S : ℕ} (s : Fin r→ℕ) (hW : r≤2^W) (hs : ∀i,s i≤S) (u v : Words r P) :
    Nat.card {z : ModelData W P S // Accepted s u v z}=DistributedBit.count s u v := by
  rw [←Nat.card_congr (acceptedEquiv s hW hs u v),Nat.card_sigma]
  have hBool : Nat.card Bool=2 := by simp [Nat.card_eq_fintype_card]
  simp only [Nat.card_prod,Nat.card_fun,Nat.card_fin,hBool,DistributedBit.count]
  apply Finset.sum_congr rfl; intro i _; ring

def pins {r P : ℕ} (u v : Words r P) : Pin r P→Bool :=
  fun x => CanonicalLift.bits P (if x.1 then v x.2.1 else u x.2.1) x.2.2

private def tagPin {r W P S : ℕ} (i : Fin W) : Port r W P S := .inr (.inl i)
private def auxPin {r W P S : ℕ} (b : Bool) (i : Fin P) : Port r W P S := .inr (.inr (.inl (b,i)))
private def extraPin {r W P S : ℕ} (i : Fin S) : Port r W P S := .inr (.inr (.inr i))
private def wordPin {r W P S : ℕ} (b : Bool) (i : Fin r) (k : Fin P) : Port r W P S := .inl (b,i,k)

def branch {r W P S : ℕ} (s : Fin r→ℕ) (hW : r≤2^W) (i : Fin r) : Expr (Port r W P S) :=
  .and (codeTest tagPin (CanonicalLift.bits W (selectTag hW i)))
    (.and (cmp P (auxPin false) (wordPin false i))
      (.and (cmp P (auxPin true) (wordPin true i))
        (every S (fun k => if k.val<s i then .constant true else .not (.input (extraPin k))))))

def formula {r W P S : ℕ} (s : Fin r→ℕ) (hW : r≤2^W) : Expr (Port r W P S) :=
  someBit r (branch s hW)

theorem formula_eval {r W P S : ℕ} (s : Fin r→ℕ) (hW : r≤2^W) (u v : Words r P) (w : Witness W P S→Bool) :
    (formula s hW).eval (Sum.elim (pins u v) w)=true ↔ Accepted s u v (interpretation W P S w) := by
  let x := Sum.elim (pins u v) w
  let z := interpretation W P S w
  have ht (i : Fin r) : ((x ∘ tagPin)=CanonicalLift.bits W (selectTag hW i)) ↔ z.tag.val=i.val := by
    change (fun k => w (.inl k))=(numeral W) _ ↔ ((numeral W).symm _).val=i.val
    have hh : ((numeral W).symm (fun k => w (.inl k))=selectTag hW i) ↔
        ((numeral W).symm (fun k => w (.inl k))).val=i.val := ⟨congrArg Fin.val,fun hh => Fin.ext hh⟩
    rw [←hh,Equiv.symm_apply_eq]
  have hu (i : Fin r) : (numeral P).symm (x ∘ wordPin false i)=u i := by
    change (numeral P).symm ((numeral P) (u i))=u i; simp
  have hv (i : Fin r) : (numeral P).symm (x ∘ wordPin true i)=v i := by
    change (numeral P).symm ((numeral P) (v i))=v i; simp
  rw [formula,some_eval]
  apply exists_congr; intro i
  change (branch s hW i).eval x=true ↔ _
  simp only [branch,Expr.eval,Bool.and_eq_true,code_eval,ht,cmp_eval,hu,hv,every_eval]
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply forall_congr'; intro k
  by_cases hk : k.val<s i
  · simp [hk,Expr.eval,not_le.mpr hk]
  · simp [hk,Expr.eval,x,extraPin,interpretation,Nat.le_of_not_gt hk]

theorem formula_cost {r W P S : ℕ} (s : Fin r→ℕ) (hW : r≤2^W) :
    (formula (P:=P) (S:=S) s hW).charge≤1+r*(50*P+4*W+4*S+14) := by
  have hb (i : Fin r) : (branch (P:=P) (S:=S) s hW i).charge≤50*P+4*W+4*S+11 := by
    have hf := every_cost S 2 (fun k : Fin S => if k.val<s i then Expr.constant true else .not (.input (extraPin (r:=r) (P:=P) (W:=W) k))) (by
      intro k; by_cases hk : k.val<s i <;> simp [hk,Expr.charge])
    have h₁ := code_cost (tagPin (r:=r) (P:=P) (S:=S)) (CanonicalLift.bits W (selectTag hW i))
    have h₂ := cmp_cost P (auxPin (W:=W) (S:=S) (r:=r) false) (wordPin false i)
    have h₃ := cmp_cost P (auxPin (W:=W) (S:=S) (r:=r) true) (wordPin true i)
    simp only [branch,Expr.charge]
    omega
  exact some_cost _ _ _ hb

#print axioms accepted_count
#print axioms formula_eval
#print axioms formula_cost

end Paper7.CountCNF
