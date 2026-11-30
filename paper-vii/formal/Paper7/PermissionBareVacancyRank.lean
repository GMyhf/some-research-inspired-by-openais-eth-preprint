import Paper7.AlgebraPermissionExposedCompactRank

/-! Finite prefix ranks are an explicit enumerating bijection. The
inverse descends the actual flags. Consecutive ranks with even first
rank stay in one fiber when all fiber boundaries have even prefix. -/
namespace Paper7.PermissionBareVacancyRank
open PermissionExposedCompactRank

def select_ (b:ℕ→Bool):ℕ→ℕ→ℕ
  | 0,_=>0
  | n+1,j=>if j<rank b n then select_ b n j else n

theorem selected (b:ℕ→Bool) (n j:ℕ) (h:j<rank b n):
    select_ b n j<n ∧ b (select_ b n j)=true ∧ rank b (select_ b n j)=j:=by
  induction n with
  | zero=>exact False.elim (Nat.not_lt_zero j h)
  | succ n ih=>
    rw [select_]
    by_cases old:j<rank b n
    · rw [if_pos old];obtain ⟨where_,live,val_⟩:=ih old;exact ⟨by omega,live,val_⟩
    · rw [if_neg old];rw [step] at h
      cases eq:b n with
      | false=>rw [eq] at h;change j<rank b n+0 at h;omega
      | true=>rw [eq] at h;change j<rank b n+1 at h;exact ⟨Nat.lt_succ_self _,rfl,by omega⟩

def mark (b:ℕ→Bool) (n:ℕ):={i:Fin n // b i.val=true}

def number (b:ℕ→Bool) (n:ℕ):mark b n≃Fin (rank b n) where
  toFun u:=⟨rank b u.val.val,ordered b u.val.isLt u.property⟩
  invFun j:=⟨⟨select_ b n j.val,(selected b n j.val j.isLt).1⟩,(selected b n j.val j.isLt).2.1⟩
  right_inv j:=Fin.ext (selected b n j.val j.isLt).2.2
  left_inv u:=by
    apply Subtype.ext;apply Fin.ext
    let j:=rank b u.val.val
    have sel:=selected b n j (ordered b u.val.isLt u.property)
    rcases lt_trichotomy (select_ b n j) u.val.val with lo|eq|hi
    · exact False.elim ((ordered b lo sel.2.1).ne sel.2.2)
    · exact eq
    · exact False.elim ((ordered b hi u.property).ne sel.2.2.symm)

theorem pair_column (b:ℕ→Bool) (stride:ℕ) (width:0<stride)
    (even:∀c,Even (rank b (c*stride))) (p u v:ℕ)
    (hu:b u=true) (ru:rank b u=2*p) (rv:rank b v=2*p+1):u/stride=v/stride:=by
  have uv:u<v:=by
    by_contra z;have le:=mono b (show v≤u by omega);omega
  have divle:u/stride≤v/stride:=Nat.div_le_div_right uv.le
  by_contra diff
  let c:=u/stride+1
  have low:u<c*stride:=(Nat.div_lt_iff_lt_mul width).mp (Nat.lt_succ_self _)
  have high:c*stride≤v:=(Nat.le_div_iff_mul_le width).mp (by dsimp only [c];omega)
  have a:=ordered b low hu;have z:=mono b high
  obtain ⟨m,hm⟩:=even c;omega

end Paper7.PermissionBareVacancyRank
#print axioms Paper7.PermissionBareVacancyRank.number
#print axioms Paper7.PermissionBareVacancyRank.pair_column
