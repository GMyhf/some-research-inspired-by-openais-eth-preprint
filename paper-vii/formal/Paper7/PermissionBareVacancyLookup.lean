import Paper7.PermissionBareVacantRun
import Paper7.PermissionBareRecordRelation
import Paper7.PermissionBareVacancyRank

/-! Look up a flag and its exact compact prefix number simultaneously.
The bounded search uses only physical cells inside the atlas, even for
invalid record candidates. -/
namespace Paper7.PermissionBareVacancyLookup
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Public
open PermissionBareRecordRelation PermissionBareVacantProgram PermissionBareVacancyRank
open PermissionExposedCompactRank
def before (x limit:Term d):Test d:=.eq ((x.plus (.constant 1)).minus limit) (.constant 0)
theorem less_ (x limit:Term d) (v:Fin d→ℕ):(before x limit).holds v ↔ x.eval v<limit.eval v:=by
  change x.eval v+1-limit.eval v=0↔_;omega

def rankSite (b n i j:Term d):Term d:=PermissionExposedShiftMachine.cellT (PermissionBarePrefixMachine.gridA b n) (n.plus (.constant 1)) i j
def flag (b n i j:Term d):Rel d:=
  .and (.pure_ (before i n)) (.and (.pure_ (before j (n.plus (.constant 1))))
    (.and (.read (b.plus i)) (.read (rankSite b n i j))))
def Table (loc n:ℕ) (m:ℤ→Bool) (f:ℕ→Bool):Prop:=
  (∀i<n,m (loc+i:ℕ)=f i) ∧ ∀i≤n,∀j≤n,
    m (PermissionExposedShiftMachine.spot ((loc+n+1)+(n+1)) (n+1) i j)=decide (j=rank f i)

theorem table_ (b n:Term 7) (v:Fin 7→ℕ) (m:ℤ→Bool) (f:ℕ→Bool) (a:Atlas b n v m f):
    Table (b.eval v) (n.eval v) m f:=a

def finish (b n:ℕ):=((b+n+1)+(n+1))+(n+1)*(n+1)
theorem end_at (b n:Term 7) (v:Fin 7→ℕ):(end_ b n).eval v=finish (b.eval v) (n.eval v):=by rw [span_];rfl
theorem rank_bounded (f:ℕ→Bool) (i:ℕ):rank f i ≤ i:=by
  induction i with
  | zero=>rfl
  | succ i ih=>rw [PermissionExposedCompactRank.step];cases f i <;>simp <;>omega

theorem found (b n i j:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (f:ℕ→Bool) (cap:ℕ)
    (table:Table (b.eval v) (n.eval v) m f) (lim:finish (b.eval v) (n.eval v)≤cap):
    (flag b n i j).holds v m cap ↔ i.eval v<n.eval v ∧ f (i.eval v)=true ∧ j.eval v=rank f (i.eval v):=by
  let x:=i.eval v;let y:=j.eval v;let B:=b.eval v;let N:=n.eval v
  change ((B+N+1)+(N+1))+(N+1)*(N+1)≤cap at lim
  have at_:(rankSite b n i j).eval v=PermissionExposedShiftMachine.spot ((B+N+1)+(N+1)) (N+1) x y:=
    PermissionExposedShiftMachine.located .. 
  have low_ (hx:x<N):(b.plus i).eval v<cap:=by change B+x<_;omega
  have high_ (hx:x<N) (hy:y≤N):(rankSite b n i j).eval v<cap:=by
    rw [at_];apply LT.lt.trans_le _ lim
    have bound:=Cuboid.inside ((B+N+1)+(N+1)) (N+1) 1 (N+1) x 0 y (by omega) (by decide) (by omega)
    simpa only [Nat.one_mul,PermissionExposedShiftMachine.spot] using bound
  change ( (before i n).holds v ∧ (before j (n.plus (.constant 1))).holds v ∧
    ((b.plus i).eval v<cap ∧ m ((b.plus i).eval v)=true) ∧ ((rankSite b n i j).eval v<cap ∧ _))↔_
  rw [less_,less_];change (x<N ∧ y<N+1 ∧ (_∧_) ∧ (_∧_))↔x<N ∧ f x=true ∧ y=rank f x
  constructor
  · rintro ⟨hx,hy,⟨_,fl⟩,_,ra⟩
    change m (B+x:ℕ)=true at fl;rw [table.1 x hx] at fl
    rw [at_,table.2 x hx.le y (by omega),decide_eq_true_eq] at ra
    exact ⟨hx,fl,ra⟩
  · rintro ⟨hx,fl,ra⟩
    have hy:y≤N:=ra.symm ▸ ((rank_bounded f x).trans hx.le)
    refine ⟨hx,by omega,⟨low_ hx,(table.1 x hx).trans fl⟩,high_ hx hy,?_⟩
    rw [at_,table.2 x hx.le y hy,decide_eq_true_eq];exact ra

theorem inverse (f:ℕ→Bool) (n i j:ℕ) (hj:j<rank f n):
    i<n ∧ f i=true ∧ j=rank f i ↔ i=select_ f n j:=by
  obtain ⟨size,active,num⟩:=selected f n j hj
  constructor
  · rintro ⟨_,yes,num'⟩
    rcases lt_trichotomy i (select_ f n j) with lo|eq|hi
    · exact False.elim ((ordered f lo yes).ne (num'.symm.trans num.symm))
    · exact eq
    · exact False.elim ((ordered f hi active).ne (num.trans num'))
  · rintro rfl;exact ⟨size,active,num.symm⟩

end Paper7.PermissionBareVacancyLookup
#print axioms Paper7.PermissionBareVacancyLookup.found
