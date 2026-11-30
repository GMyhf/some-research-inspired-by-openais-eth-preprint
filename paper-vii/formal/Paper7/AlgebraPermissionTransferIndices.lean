import Paper7.AlgebraPermissionTransferCoefficientHeight

/-! Enumerate the four homogeneous exponents in lexicographic order
using three real counters. The fourth is forced by the degree. -/
namespace Paper7.PermissionTransferIndices
open Finset PermissionTransferRank
open scoped BigOperators

def total {h:ℕ} (s:Sample h):ℕ:=s.1.val+s.2.1.val+s.2.2.val
abbrev Good (h:ℕ):={s:Sample h // total s≤h}

def digits {h:ℕ} (s:Good h):Fin 4→ℕ:=
  ![s.val.1.val,s.val.2.1.val,s.val.2.2.val,h-total s.val]

theorem degree {h:ℕ} (s:Good h):∑i:Fin 4,digits s i=h:=by
  have ok:=s.property
  rw [Fin.sum_univ_four]
  dsimp [digits,total] at *
  omega

noncomputable def forward {h:ℕ} (m:Col h):Good h:=by
  let a:=expn m
  have bound:a 0+a 1+a 2+a 3=h:=by simpa only [Fin.sum_univ_four,a,add_assoc] using exponent m
  exact ⟨(⟨a 0,by omega⟩,⟨a 1,by omega⟩,⟨a 2,by omega⟩),by dsimp [total];omega⟩

theorem original {h:ℕ} (m:Col h):digits (forward m)=expn m:=by
  have bound:=exponent m;rw [Fin.sum_univ_four] at bound
  funext i;fin_cases i <;> dsimp [digits,forward,total];omega

theorem digits_injective {h:ℕ}:Function.Injective (digits (h:=h)):=by
  intro a b eq
  apply Subtype.ext;apply Prod.ext
  · exact Fin.ext (congrFun eq 0)
  · exact Prod.ext (Fin.ext (congrFun eq 1)) (Fin.ext (congrFun eq 2))

noncomputable def index (h:ℕ):Good h≃Col h where
  toFun s:=(Sym.equivNatSum (Fin 4) h).symm ⟨(Finsupp.equivFunOnFinite.symm (digits s)),by
    rw [Finsupp.sum_fintype _ _ (fun _=>rfl)];exact degree s⟩
  invFun:=forward
  left_inv s:=by
    apply digits_injective
    rw [original];simp only [expn,Equiv.apply_symm_apply];rfl
  right_inv m:=by
    apply (injection h)
    ext i
    simp only [expn,Equiv.apply_symm_apply]
    exact congrFun (original m) i

theorem index_digit (s:Good h) (i:Fin 4):expn (index h s) i=digits s i:=by
  simp [index,expn]

def grid (h:ℕ):List (Sample h):=(List.finRange (h+1)).product ((List.finRange (h+1)).product (List.finRange (h+1)))
theorem grid_all (s:Sample h):s∈grid h:=by rcases s with ⟨i,j,k⟩;simp [grid]
theorem grid_nodup (h:ℕ):(grid h).Nodup:=(List.nodup_finRange _).product ((List.nodup_finRange _).product (List.nodup_finRange _))

def list (h:ℕ):List (Sample h):=(grid h).filter fun s=>decide (total s≤h)
def get {h:ℕ} (i:Fin (list h).length):Good h:=
  ⟨(list h).get i,by
    have mem:(list h).get i∈(grid h).filter (fun s:Sample h=>decide (total s≤h)):=List.get_mem _ _
    exact of_decide_eq_true (List.mem_filter.mp mem).2⟩

theorem get_bijective (h:ℕ):Function.Bijective (get (h:=h)):=by
  constructor
  · intro a b eq;exact (List.nodup_iff_injective_get.mp ((grid_nodup h).filter _)) (congrArg Subtype.val eq)
  · intro s
    have mem:s.val∈list h:=List.mem_filter.mpr ⟨grid_all _,decide_eq_true s.property⟩
    obtain ⟨i,hval⟩:=List.mem_iff_get.mp mem
    exact ⟨i,Subtype.ext hval⟩

noncomputable def order (h:ℕ):Fin (list h).length≃Col h:=
  (Equiv.ofBijective get (get_bijective h)).trans (index h)

theorem order_digit (i:Fin (list h).length) (j:Fin 4):expn (order h i) j=digits (get i) j:=index_digit .. 

#print axioms degree
#print axioms order_digit
#print axioms get_bijective
end Paper7.PermissionTransferIndices
