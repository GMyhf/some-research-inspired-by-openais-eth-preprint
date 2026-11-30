import Paper7.AlgebraPermissionAtomicNormal

/-! Total control with arbitrarily many state visits, dynamic addresses and
low-threshold observations. On a finite full input box, total halting supplies
a derived uniform unrolling height even when neither the state space nor the
program's global number of possible histories has been bounded in advance. -/
namespace Paper7.AtomicLoops
open FinitePrecision AtomicProgram AtomicNecessity
variable {I S:Type} [DecidableEq I] {w:I→ℕ} {c p:ℕ} {L:List ℕ}

theorem restrict {D E:Set (Cube w)} {f:Cube w→Word p} (h:Build w c D L p f) (sub:E⊆D):
    Build w c E L p f:=by
  induction h generalizing E with
  | atom D L i hp=>exact .atom _ _ _ hp
  | const D L p hp z=>exact .const _ _ _ hp _
  | add _ _ ia ib=>exact .add (ia sub) (ib sub)
  | sub _ _ ia ib=>exact .sub (ia sub) (ib sub)
  | mul _ _ ia ib=>exact .mul (ia sub) (ib sub)
  | inv _ legal ih=>exact .inv (ih sub) (fun x hx=>legal x (sub hx))
  | resize q ok _ ih=>exact .resize q ok (ih sub)
  | keep a _ ih=>exact .keep a (ih sub)
  | shift cap pos _ legal ih=>exact .shift cap pos (ih sub) (fun x hx=>legal x (sub hx))
  | agree _ eq ih=>exact .agree (ih sub) (fun x hx=>eq x (sub hx))
  | branch t real low _ _ _ test left right=>
    exact .branch t real low (test sub) (left (fun _ hx=>⟨sub hx.1,hx.2⟩)) (right (fun _ hx=>⟨sub hx.1,hx.2⟩))

inductive Action (w:I→ℕ) (c p:ℕ) (S:Type)
  | halt (result:Cube w→Word p)
  | inspect (q t:ℕ) (real:t<q) (low:t<c) (word:Cube w→Word q) (next:Bool→S)

variable (M:S→Action w c p S)
def run:(fuel:ℕ)→S→Cube w→Option (Word p)
  | 0,_,_=>none
  | n+1,s,x=>match M s with
    | .halt value=>some (value x)
    | .inspect _ t _ _ word next=>run n (next ((word x).val.testBit t)) x

inductive Visits (start:S) (x:Cube w):S→Prop
  | init:Visits start x start
  | move {s q t real low word next}:
      Visits start x s→M s=.inspect q t real low word next→Visits start x (next ((word x).val.testBit t))

def domain (start s:S):Set (Cube w):={x | Visits M start x s}
def Enabled (start:S) (L:List ℕ):Prop:=∀s,match M s with
  | .halt f=>Build w c (domain M start s) L p f
  | .inspect q _ _ _ v _=>Build w c (domain M start s) L q v

omit [DecidableEq I] in
theorem monotone_ (s:S) (x:Cube w) {n m:ℕ} (nm:n≤m) {z:Word p} (value:run M n s x=some z):
    run M m s x=some z:=by
  induction n generalizing s m with
  | zero=>simp [run] at value
  | succ n ih=>
    cases m with
    | zero=>omega
    | succ m=>
      cases e:M s with
      | halt v=>simpa only [run,e] using value
      | inspect q t real low v next=>
        simp only [run,e] at value ⊢
        exact ih _ (by omega) value

theorem unroll (start:S) (legal:Enabled M start L) (hp:0<p) (n:ℕ) (s:S) (D:Set (Cube w))
    (reach:D⊆domain M start s) (f:Cube w→Word p) (results:∀x∈D,run M n s x=some (f x)):Build w c D L p f:=by
  induction n generalizing D s with
  | zero=>
    apply (Build.const _ _ _ hp 0).agree
    intro x hx
    have impossible:=results x hx
    simp [run] at impossible
  | succ n ih=>
    have premise:=legal s
    cases e:M s with
    | halt v=>
      rw [e] at premise
      apply (restrict premise reach).agree
      intro x hx
      simpa only [run,e,Option.some.injEq] using results x hx
    | inspect q t real low word next=>
      rw [e] at premise
      have child (side:Bool):Build w c (cell w D word t side) L p f:=by
        refine ih (next side) _ ?_ ?_
        · intro x hx
          exact hx.2 ▸ Visits.move (reach hx.1) e
        · intro x hx
          simpa only [run,e,hx.2] using results x hx.1
      exact Build.branch t real low (restrict premise reach) (child false) (child true)

theorem total [Fintype I] (start:S) (legal:Enabled M start L) (hp:0<p) (f:Cube w→Word p)
    (halt:∀x,∃n,run M n start x=some (f x)):∃h,(∀x,run M h start x=some (f x)) ∧ Build w c Set.univ L p f:=by
  classical
  choose len val using halt
  let h:=Finset.univ.sup len
  have H (x:Cube w):run M h start x=some (f x):=
    monotone_ M start x (Finset.le_sup (s:=Finset.univ) (f:=len) (Finset.mem_univ x)) (val x)
  exact ⟨h,H,unroll M start legal hp h start Set.univ (fun _ _=>Visits.init) f (fun x _=>H x)⟩

#print axioms unroll
#print axioms total
end Paper7.AtomicLoops
