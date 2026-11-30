import Paper7.MainUniformJetAddresses

/-! All pointer widths and literal lengths are checked on the emitted
rows. The cost of the full rectangle controls every absolute register. -/
namespace Paper7.MainUniform.JetCompilation
open Postfix Dag

def LeafOK (B W m:ℕ) (a:Arg):Prop:=a.dag.fits B W ∧ a.dag.legal W m 0

def TokenOK (B W m i:ℕ):Token J→Prop
  | .leaf v=>∀j,LeafOK B W m (v j)
  | .op _ r=>0 < r ∧ r < i

theorem base_next (J i:ℕ):base J (i+1)=base J i+stride J:=Nat.succ_mul .. 
theorem time_legal {B W m:ℕ} {a:Arg} (ok:LeafOK B W m a) (p:ℕ):a.dag.legal W m p:=by
  cases a with|input _=>exact ok.2|rational _ _=>exact ok.2

theorem checked (B W m i:ℕ) (t:Token J) (ok:TokenOK B W m i t) (width:2≤W) (room:base J (i+1)≤2^B):
    Checked B W m (base J i) (rows W i t):=by
  apply Rectangle.checked B W m (base J i) J (line J) (activeCol W i t) (fun j hj=>by rw [activeCol,dif_pos hj,col_len])
  intro j hj
  let k:Fin J:=⟨j,hj⟩
  rw [activeCol,dif_pos hj]
  change Checked B W m (anchor J i j) (col W i t k)
  have last_:anchor J i j+line J≤base J (i+1):=by
    rw [base_next];have a:=Nat.mul_le_mul_right (line J) hj;rw [Nat.succ_mul] at a;unfold anchor stride;omega
  have bef:base J i≤anchor J i j:=Nat.le_add_right .. 
  have bt:base J i ≤ 2^B:=bef.trans ((Nat.le_add_right _ _).trans (last_.trans room))
  have zfit:=zero_fit B W
  have zlegal:=zero_legal W m (anchor J i j) width
  have at_gate {u:ℕ} (good:u < base J i):(.gate u:Atom).fits B W ∧ (.gate u:Atom).legal W m (anchor J i j):=
    ⟨good.trans_le bt,good.trans_le bef⟩
  have seed_ok:(seed W i t k).a.fits B W ∧ (seed W i t k).b.fits B W ∧
      (seed W i t k).a.legal W m (anchor J i j) ∧ (seed W i t k).b.legal W m (anchor J i j):=by
    cases t with
    | leaf v=>exact ⟨(ok k).1,zfit,time_legal (ok k) _,zlegal⟩
    | op mode r=>
      have past:=older ok
      cases mode with
      | true=>exact ⟨zfit,zfit,zlegal,zlegal⟩
      | false=>
        have l:=at_gate (reg_below past.1 k.isLt);have rr:=at_gate (reg_below past.2 k.isLt)
        exact ⟨l.1,rr.1,l.2,rr.2⟩
  apply Column.checked B W m (anchor J i j) J _ _ _ (last_.trans room) seed_ok
  intro h _
  have legal:=zero_legal W m (anchor J i j+2*h+1) width
  cases t with
  | leaf _=>exact ⟨zfit,zfit,legal,legal⟩
  | op mode r=>
    have past:=older ok
    cases mode with
    | false=>exact ⟨zfit,zfit,legal,legal⟩
    | true=>
      by_cases small:h≤k.val
      · simp only [factors,if_pos small]
        have l:=reg_below past.1 (small.trans_lt k.isLt);have rr:=reg_below past.2 ((Nat.sub_le k.val h).trans_lt k.isLt)
        change _ < _ ∧ _ < _ ∧ _ < _ ∧ _ < _
        exact ⟨l.trans_le bt,rr.trans_le bt,by omega,by omega⟩
      · simp only [factors,if_neg small];exact ⟨zfit,zfit,legal,legal⟩
end Paper7.MainUniform.JetCompilation
#print axioms Paper7.MainUniform.JetCompilation.checked
