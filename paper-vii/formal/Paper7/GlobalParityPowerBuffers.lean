import Paper7.GlobalParityBuiltProduct

/-! Bounds and numerical contents of the actual buffers used by
successive field products. The first coordinate of one is the original
tower basis vector even at degree one. -/
noncomputable section
namespace Paper7.GlobalParityFieldArithmetic
open GlobalParityBinaryTower GlobalParityBinaryQuadratic GlobalParityTowerStructure GlobalParityFieldMachine
open GlobalParityTowerWords GlobalParityTowerPower PermissionExposedGrid4 QuadraticVerifier.RankReduction.Tape
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
def Table (i B K:ℕ) (m:ℤ→Bool):Prop:=∀a b c:Fin (width i),
  index B (width i) (width i) (width i) (width i) a b c<K ∧
  m (index B (width i) (width i) (width i) (width i) a b c:ℕ)=bit (triple (tower i) a b c)
def Holds (i A:ℕ) (m:ℤ→Bool) (x:(tower i).K):Prop:=view m A (width i)=inputWord i x
theorem moved (i A K:ℕ) (m q:ℤ→Bool) (same:agree K q m) (bound:A+width i≤K) (x:(tower i).K) (old:Holds i A m x):
    Holds i A q x:=by
  unfold Holds at *;rw [←old,view_ofFn,view_ofFn];apply congrArg List.ofFn;funext j;exact same _ (by omega)
theorem table_kept (i B K K':ℕ) (m q:ℤ→Bool) (same:agree K q m) (bound:K≤K') (T:Table i B K m):Table i B K' q:=by
  intro a b c;obtain ⟨lt,eq⟩:=T a b c;exact ⟨lt.trans_le bound,(same _ lt).trans eq⟩
theorem from_buffers (i:ℕ) (B M A D dest:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (size:M.eval v=width i)
    (x y:(tower i).K) (hx:Holds i (A.eval v) m x) (hy:Holds i (D.eval v) m y)
    (lx:A.eval v+width i≤dest.eval v) (ly:D.eval v+width i≤dest.eval v) (tab:Table i (B.eval v) (dest.eval v) m):
    let out:=rows 0 m ((multiply B M A D dest).rows v)
    agree (dest.eval v) out m ∧ Holds i (dest.eval v) out (x*y):=by
  exact multiplied i B M A D dest v m size x y
    (fun a=>⟨by omega,view_field m _ _ _ hx a⟩) (fun a=>⟨by omega,view_field m _ _ _ hy a⟩) tab
theorem unit_bit (i:ℕ) (j:Fin (width i)):bit ((tower i).coords 1 j)=decide (j.val=0):=by
  rw [←unit_];induction i with
  | zero=>fin_cases j;rfl
  | succ i ih=>
    refine Fin.addCases (fun a=>?_) (fun b=>?_) j
    · change bit (join (unit i) 0 (Fin.castAdd _ a))=decide (a.val=0)
      rw [show join (unit i) 0 (Fin.castAdd _ a)=unit i a from Fin.append_left ..];exact ih a
    · change bit (join (unit i) 0 (Fin.natAdd _ b))=decide (width i+b.val=0)
      rw [show join (unit i) 0 (Fin.natAdd _ b)=0 from Fin.append_right ..]
      have pos:0<width i:=by rw [dimension];exact Nat.two_pow_pos _
      rw [decide_eq_false (by omega)];rfl
#print axioms from_buffers
#print axioms unit_bit
end Paper7.GlobalParityFieldArithmetic
end
