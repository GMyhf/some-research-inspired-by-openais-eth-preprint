import Paper7.MainUniformScopeIndices

/-! Actual tag dispatch, occurrence lookups, time digits and integer
weights for each indexed comparison row. The source supplies only
the two incidence columns and the finite public design parameters. -/
noncomputable section
namespace Paper7.MainUniform.Scope
open NativeDfsControl NativeDfsControl.Files Numbers Labels

theorem split_file {α:Type} (s:α→Word) (m n a:α→ℕ) (pos:∀x,0<m x) (nonzero:∀x,0<n x)
    (M:N s m) (N_:N s n) (A:N s a):
    N s (fun x=>(split (m x) (n x) (pos x) (nonzero x) (a x)).1.val) ∧
    N s (fun x=>(split (m x) (n x) (pos x) (nonzero x) (a x)).2.val):=
  ⟨rem_ (quot A N_ nonzero) M pos,rem_ A N_ nonzero⟩

theorem select4 {α:Type} (s:α→Word) (j:α→Fin 4) (a b c d:α→ℕ)
    (i:N s (fun v=>(j v).val)) (A:N s a) (B:N s b) (C:N s c) (D:N s d):
    N s (fun x=>![a x,b x,c x,d x] (j x)):=by
  apply (chooseN (equals i (const s 0)) A
    (chooseN (equals i (const s 1)) B (chooseN (equals i (const s 2)) C D))).congr
  intro x;dsimp only
  generalize j x=z
  fin_cases z <;>rfl

namespace Input
variable {α:Type} (s:α→Word) (C:α→Input) (actual:Computes s (fun x=>(C x).file))
variable (z:α→ℕ) (rank:N s z)
include actual rank

theorem time_parts:
    N s (fun x=>((C x).timeID (z x)).1.val) ∧ N s (fun x=>((C x).timeID (z x)).2.val):=
  split_file s _ _ _ (fun x=>(C x).nodes) (fun x=>Nat.mul_pos (C x).variable_pos (C x).variable_pos)
    (arg s C actual 3) (grid s C actual) (minus rank (incidences s C actual))

theorem key_field (d:α→Fin 4) (slot:N s (fun x=>(d x).val)):N s (fun x=>(C x).keyAt (z x) (d x)):=by
  let sites:α→ℕ:=fun x=>(C x).I
  let vars_:α→ℕ:=fun x=>(C x).V
  let I_:N s sites:=arg s C actual 2
  let V_:N s vars_:=arg s C actual 0
  have ids:=split_file s sites sites z (fun x=>(C x).sites) (fun x=>(C x).sites) I_ I_ rank
  let i:=fun x=>((C x).siteIDs (z x)).1
  let j:=fun x=>((C x).siteIDs (z x)).2
  have local_:=select4 s d _ _ _ _ slot (var_ s C actual i ids.1) (var_ s C actual j ids.2)
    (plus V_ (fac_ s C actual i ids.1)) (plus V_ (fac_ s C actual j ids.2))
  have time_:=time_parts s C actual z rank
  have pair_:=split_file s vars_ vars_ (fun x=>((C x).timeID (z x)).2.val)
    (fun x=>(C x).variable_pos) (fun x=>(C x).variable_pos) V_ V_ time_.2
  have group_:=select4 s d _ _ _ _ slot pair_.1 pair_.2 pair_.1 pair_.2
  apply (chooseN (lt_ rank (incidences s C actual)) local_ group_).congr
  intro x;simp only [Source.keyAt,decide_eq_true_eq];rfl

theorem weight_field (y:(x:α)→Fin 4→Fin (C x).words) (digits:∀d,N s (fun x=>(y x d).val)):
    N s (fun x=>(C x).pay (z x) (y x)):=by
  have t:=time_parts s C actual z rank
  let a:=fun x=>((C x).timeID (z x)).1
  have v0:=digit_ s C actual a (fun x=>y x 0) t.1 (digits 0)
  have v1:=digit_ s C actual a (fun x=>y x 1) t.1 (digits 1)
  have zero:=const s 0
  have first_:=chooseN (equals (digits 0) (digits 1)) (chooseN (equals (digits 2) (digits 3)) (azg s C actual) zero) zero
  have second_:=chooseN (equals v0 v1) (azi s C actual) zero
  apply (chooseN (lt_ rank (incidences s C actual)) first_ second_).congr;intro x
  simp only [Source.pay,decide_eq_true_eq,Fin.val_inj]
  by_cases h:(y x 0)=(y x 1)
  · simp [h,a]
  · simp [h,a]
end Input
end Paper7.MainUniform.Scope
#print axioms Paper7.MainUniform.Scope.Input.key_field
#print axioms Paper7.MainUniform.Scope.Input.weight_field
