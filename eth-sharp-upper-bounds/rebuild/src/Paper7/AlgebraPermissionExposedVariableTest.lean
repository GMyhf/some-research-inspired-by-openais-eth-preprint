import Paper7.AlgebraPermissionExposedCursorRun
import Paper7.AlgebraPermissionExposedInputPointer
import Paper7.CircuitLanguageResidueDeclared

/-! Match an actual variable identifier against a signed source
literal. The candidate row start comes from the physical cursor table
and the pointer comparison reads its complete original binary field. -/
namespace Paper7.PermissionExposedVariableTest
open DefinitionalCNF PermissionIndexedFile PermissionExposedInputFile PermissionExposedInputCursor
  PermissionExposedArityTest PermissionExposedPackingFormula
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree CircuitLanguages.Preparation ResidueVerdict
open scoped Classical

def guardF (B L c s:Term d) (k:ℕ):Formula d:=
  .branch ((s.plus (skipT B k)).minus L) (.constant 0)
    (Formula.binary (· && ·) (.bit (loc L c s)) (PermissionExposedArityTest.formula k s)) (.fixed false)
def pointerT (B s:Term d) (k j:ℕ):=
  ((s.plus (.constant (k+1))).plus ((Term.constant j).times (B.plus (.constant 1)))).plus (.constant 1)
def record (B L N var c s dst:Term d) (k j:ℕ):Family d:=
  ResidueVerdict.both dst ((guardF B L c s k).source dst) (ResidueDeclared.code N var (pointerT B s k j) B (next dst))

def Known {n:ℕ} (F:CNF (Fin n)) (raw:ℤ→Bool):Prop:=
  agree (write F).length (NativeBinary.memory (write F)) raw ∧
    ∀c≤F.length,∀s≤(write F).length,raw (site (write F).length c s)=decide (s=start F c)
def Match {n:ℕ} (F:CNF (Fin n)) (c:Fin F.length) (s k j v:ℕ):Prop:=
  s=start F c.val ∧ k=F[c].length ∧ ∃a:j<F[c].length,(F[c][j]'a).1.val=v
theorem addr (B s:Term d) (v:Fin d→ℕ) (k j:ℕ):(pointerT B s k j).eval v=s.eval v+(k+1)+j*(B.eval v+1)+1:=by
  simp only [pointerT,Term.plus,Term.times_value,Term.eval,Bin.eval]

theorem guarded {n:ℕ} (F:CNF (Fin n)) (raw:ℤ→Bool) (known:Known F raw)
    (B L c s:Term d) (v:Fin d→ℕ) (k cap:ℕ) (row:Fin F.length)
    (bb:B.eval v=width n F.length) (ll:L.eval v=(write F).length) (cc:c.eval v=row.val)
    (sl:s.eval v≤L.eval v) (cap_:L.eval v+(F.length+1)*(L.eval v+1)≤cap):
    Means (guardF B L c s k) v raw cap (s.eval v=start F row.val ∧ k=F[row].length):=by
  let S:=s.eval v;let l:=L.eval v
  have length_:0<1+k*(B.eval v+2):=by omega
  have useful:k+1≤skip (B.eval v) k:=by unfold skip;nlinarith only [Nat.zero_le (k*B.eval v),Nat.zero_le k]
  by_cases window:s.eval v+skip (B.eval v) k≤L.eval v
  · apply PermissionExposedPackingFormula.if_true _ _ _ _ (by change s.eval v+(skipT B k).eval v-L.eval v=0;rw [skipped];omega)
    have addr_:(loc L c s).eval v=site (write F).length row.val (s.eval v):=by rw [located,ll,cc]
    have z:Means (.bit (loc L c s)) v raw cap (s.eval v=start F row.val):=by
      apply read_
      · rw [addr_]
        have fine:=Cuboid.inside (write F).length (F.length+1) 1 ((write F).length+1) row.val 0 (s.eval v)
          (by have:=row.isLt;omega) (by decide) (by omega)
        rw [Nat.one_mul,←ll] at fine;rw [←ll];exact fine.trans_le cap_
      · rw [addr_,known.2 _ row.isLt.le _ (sl.trans_eq ll),decide_eq_true_eq]
    have bounds_:s.eval v+k<L.eval v:=by omega
    have ar:=checked k s v raw cap (by omega)
    apply equal (both _ _ z ar)
    apply and_congr_right;intro start_
    rw [start_]
    rw [←PermissionExposedArityTest.actual F row k]
    unfold headerOK;constructor <;> intro yes t ht
    · rw [known.1 _ (by omega)];exact yes _ ht
    · rw [←known.1 _ (by omega)];exact yes _ ht
  · apply PermissionExposedPackingFormula.if_false _ _ _ _ (by change s.eval v+(skipT B k).eval v-L.eval v≠0;rw [skipped];omega)
    apply equal (no ..);constructor
    · simp
    · rintro ⟨src,ep⟩
      have limit:=room F row
      unfold skip at window
      rw [src,ep,bb,ll] at window;omega

theorem pointer_fit {n:ℕ} (F:CNF (Fin n)) (c:Fin F.length) (j:Fin F[c].length):
    pos F c j.val+1+width n F.length≤(write F).length:=by
  let B:=width n F.length
  calc pos F c j.val+1+B=start F c.val+F[c].length+1+(j.val+1)*(B+1):=by unfold pos;dsimp [B];ring
       _ ≤ start F c.val+F[c].length+1+F[c].length*(B+1):=Nat.add_le_add_left (Nat.mul_le_mul_right (B+1) j.isLt) _
       _ = start F c.val+1+F[c].length*(B+2):=by ring
       _ ≤ (write F).length:=room F c

theorem original {n:ℕ} (F:CNF (Fin n)) (raw:ℤ→Bool) (known:Known F raw) (c:Fin F.length) (j:Fin F[c].length):
    ResidueSlices.number raw (pos F c j.val+1) (width n F.length)=F[c][j].1.val:=by
  have size:=pointer_fit F c j
  have eq:ResidueSlices.number raw (pos F c j.val+1) (width n F.length)=
      ResidueSlices.number (NativeBinary.memory (write F)) (pos F c j.val+1) (width n F.length):=by
    apply congrArg FiniteThreshold.number;funext u
    exact (known.1 _ (by have:=u.isLt;omega)).symm
  exact eq.trans (original_pointer F c j)

theorem tested {n:ℕ} (F:CNF (Fin n)) (raw:ℤ→Bool) (known:Known F raw)
    (B L N var c s dst:Term d) (v:Fin d→ℕ) (row:Fin F.length) (k j:ℕ) (jk:j<k)
    (bb:B.eval v=width n F.length) (ll:L.eval v=(write F).length) (cc:c.eval v=row.val) (sl:s.eval v≤L.eval v)
    (cap:L.eval v+(F.length+1)*(L.eval v+1)≤N.eval v) (buf:(pointerT B s k j).eval v+B.eval v≤N.eval v)
    (small:var.eval v≤N.eval v) (after:N.eval v≤dst.eval v):
    Works (N.eval v) (record B L N var c s dst k j) dst v raw (decide (Match F row (s.eval v) k j (var.eval v))):=by
  classical
  have ch:=guarded F raw known B L c s v k (N.eval v) row bb ll cc sl cap
  have a:=ResidueVerdict.formula (N.eval v) (guardF B L c s k) dst v raw ch.1 after
  have b:=ResidueDeclared.result N var (pointerT B s k j) B (next dst) v raw buf small (by change _≤dst.eval v+1;omega)
  have combine:=conjunction (N.eval v) dst v raw after _ _ _ _ a b
  have result_:((guardF B L c s k).value v raw && decide (ResidueSlices.number raw ((pointerT B s k j).eval v) (B.eval v)=var.eval v))=
      decide (Match F row (s.eval v) k j (var.eval v)):=by
    apply Bool.eq_iff_iff.mpr;rw [Bool.and_eq_true,ch.2,decide_eq_true_eq,decide_eq_true_eq]
    have pointer_ (hs:s.eval v=start F row.val) (hk:k=F[row].length):
        ResidueSlices.number raw ((pointerT B s k j).eval v) (B.eval v)=(F[row][j]'(jk.trans_eq hk)).1.val:=by
      let J:Fin F[row].length:=⟨j,jk.trans_eq hk⟩
      have at_:(pointerT B s k j).eval v=pos F row j+1:=by rw [addr,hs,hk,bb];unfold pos;omega
      rw [at_,bb];exact original F raw known row J
    constructor
    · rintro ⟨⟨hs,hk⟩,ptr⟩
      exact ⟨hs,hk,jk.trans_eq hk,(pointer_ hs hk).symm.trans ptr⟩
    · rintro ⟨hs,hk,_,actual⟩
      exact ⟨⟨hs,hk⟩,(pointer_ hs hk).trans actual⟩
  exact result_ ▸ combine

#print axioms tested
end Paper7.PermissionExposedVariableTest
