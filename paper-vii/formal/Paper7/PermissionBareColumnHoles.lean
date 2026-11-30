import Paper7.PermissionBareWholeSlots

/-! Every old occurrence contributes both of its ends in the very
same column. At every column boundary, this gives an even number of
occupied baseline seats and therefore an even number of vacancies. -/
namespace Paper7.PermissionBareWholeSlots
open PermissionBareSegmentBits PermissionBareVacantRows PermissionExposedFirstFit
open PermissionBareVacancyRank PermissionExposedCompactRank
variable {q:ℕ} [NeZero q]

theorem partition_ (f:ℕ→Bool) (n:ℕ):
    rank f n+Fintype.card {i:Fin n // f i.val≠true}=n:=by
  let p:Fin n→Prop:=fun i=>f i.val=true
  let E:=Equiv.sumCompl p
  have eq:=Fintype.card_congr E
  rw [Fintype.card_sum] at eq
  let num:{i:Fin n // p i}≃Fin (rank f n):=number f n
  have yes_:Fintype.card {i:Fin n // p i}=rank f n:=(Fintype.card_congr num).trans (Fintype.card_fin _)
  rw [yes_,Fintype.card_fin] at eq;exact eq

private theorem flagged (R K H:ℕ) (es:ℕ→Pair q) (s:ℕ):vacant R K es H s≠true ↔ Old R K es H s:=by
  classical
  exact (not_congr (vacancy ..)).trans not_not

theorem column_count (R K H:ℕ) (es:ℕ→Pair q) (fit:∀i:Fin K,∀b,ordinal R es i.val b<R)
    (room:R≤H) (hp:0<H) (c:ℕ):
    rank (vacant R K es H) (c*span q H)+
      2*Fintype.card {i:Fin K // 4096*(color R es i.val).val<c}=c*span q H:=by
  let U:={i:Fin K // 4096*(color R es i.val).val<c}
  let S:=c*span q H;let bs:=vacant R K es H
  let Y:={i:Fin S // bs i.val≠true}
  have sPos:0<span q H:=Nat.mul_pos (Nat.mul_pos (by decide) (NeZero.pos q)) hp
  have below (i:Fin K) (b:Bool):
      wire R es H (i.val,b)<S ↔ 4096*(color R es i.val).val<c:=by
    rw [←ordered_column R es H (i.val,b) ((fit i b).trans_le room)]
    exact (Nat.div_lt_iff_lt_mul sPos).symm
  let make (u:U×Bool):Y:=
    ⟨⟨wire R es H (u.1.val.val,u.2),(below u.1.val u.2).mpr u.1.property⟩,
      (flagged ..).mpr ((complete R K H es _ fit).mpr ⟨u.1.val,u.2,rfl⟩)⟩
  have bij:Function.Bijective make:=by
    constructor
    · rintro ⟨i,b⟩ ⟨j,e⟩ eq
      have pair:=distinct R K H es (fun u z=>(fit u z).trans_le room)
        (a₁:=(i.val,b)) (a₂:=(j.val,e)) (congrArg (fun z:Y=>z.val.val) eq)
      exact Prod.ext (Subtype.ext (congrArg Prod.fst pair)) (congrArg (fun a:Fin K×Bool=>a.2) pair)
    · intro y
      obtain ⟨i,b,hi⟩:=(complete R K H es y.val.val fit).mp ((flagged ..).mp y.property)
      exact ⟨(⟨i,(below i b).mp (hi ▸ y.val.isLt)⟩,b),Subtype.ext (Fin.ext hi)⟩
  have n:Fintype.card Y=2*Fintype.card U:=by
    rw [←Fintype.card_congr (Equiv.ofBijective make bij),Fintype.card_prod,Fintype.card_bool,Nat.mul_comm]
  have total:=partition_ bs S
  change rank bs S+Fintype.card Y=S at total
  exact n ▸ total

theorem even_prefix (R K:ℕ) (es:ℕ→Pair q) (positive:0<R) (fit:∀i:Fin K,∀b,ordinal R es i.val b<R) (c:ℕ):
    Even (rank (vacant R K es (R+R)) (c*span q (R+R))):=by
  let t:=Fintype.card {i:Fin K // 4096*(color R es i.val).val<c}
  let n:=c*(4096*q)*R
  have all_:=column_count R K (R+R) es fit (by omega) (by omega) c
  have length_:c*span q (R+R)=2*n:=by unfold span n;ring
  change rank _ _+2*t=_ at all_
  refine ⟨n-t,?_⟩;omega

end Paper7.PermissionBareWholeSlots
#print axioms Paper7.PermissionBareWholeSlots.even_prefix
