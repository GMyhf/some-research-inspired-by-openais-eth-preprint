import Paper7.OrdinaryMenuBoundaryRootGrid
import Paper7.NativeDfsPointScan

/-! A positive-only question consists of the given ordinary formula,
the retained point, the index of its complete probe, its base coordinate,
and the requested position above the original positive-only cut. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.Boundary.Literal.Original
open LiteralFiles LiteralFiles.Layout NativeDfsControl NativeDfsControl.Files NativeValueOracle
open WordClass.Physical MainUniform.Numbers NativeDfsActive NativeDfsActive.History
open NativeDfsLagrange.Original OrdinaryMenuProbe NativePublicNumbers PermissionModulusSchedule
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical
attribute [local irreducible] Prints Computes PermissionModulusLift.lifted
structure ProbeAddress (J:Type) (Node:J→Type) (many:(j:J)→Node j→ℕ) (basis:J→ℕ)
    (clock:(j:J)→Node j→ℕ) (threshold:J→ℕ) where
  job : J
  point : Node job
  probe : Fin (many job point)
  coordinate : Fin (basis job)
  digit : Fin (clock job point)
  high : threshold job≤digit.val

abbrev Address (δ:ℕ) (three:3≤δ) := ProbeAddress (Job (δ:=δ)) (fun j=>(grid three j).z.points)
  (fun j t=>(grid three j).count t) (fun j=>degree j.l.scale) (fun j t=>(grid three j).w t) cut
namespace Address
variable {δ:ℕ} {three:3≤δ}
abbrev ticket (q:Address δ three) : Ticket three q.job := ⟨q.point,q.probe⟩
def ask (q:Address δ three) : Physical.Bounded.Ask δ :=
  ⟨⟨sample three q.job q.ticket,⟨0,Nat.zero_lt_succ 0⟩,q.coordinate⟩,q.digit⟩
def compact (q:Address δ three) : Files.Word :=
  pair (pair (pair q.job.raw (tally q.point.val.val)) (tally q.probe.val))
    (pair (tally q.coordinate.val) (tally q.digit.val))
theorem bounds (q:Address δ three) : q.job.l.M/(4*2^q.job.l.a)≤q.ask.digit.val ∧
    q.ask.digit.val<(grid three q.job).w q.point := ⟨q.high,q.digit.isLt⟩
theorem mode_number {a b:ℕ} (eq:a=b) (t:FinitePrecision.Word (a+1)) :
    (RootJob.mode eq t).val=t.val := by subst b;rfl
theorem expanded : Prints (compact (δ:=δ) (three:=three)) (Physical.Bounded.Ask.source∘ask) := by
  let S:=compact (δ:=δ) (three:=three)
  let rd:=copy S
  let f:=fun q:Address δ three=>q.job
  let n:=fun q:Address δ three=>(grid three q.job).node q.point
  let data:=fun q:Address δ three=>data_ three q.job q.ticket
  have given : Prints S (raw∘f):=rd.first.first.first
  have point : Num S (fun q=>q.point.val.val):=rd.first.first.second
  have header : Prints S (NodePoint.file∘n):=
    (given.then_ ((parent_file three).reindex f)).both point
  have dataFile : Prints S (fun q=>(data q).source):=by
    apply tuple_written S (fun q=>(data q).v)
    intro k
    fin_cases k
    · exact given.then_ (LiteralFiles.Layout.measure.reindex (fun q:Address δ three=>q.job.l))
    · exact header.then_ ((NodePoint.field 7).reindex n)
    · exact constant S (tally 1)
    · exact rd.first.second
  have mode : Num S (fun q=>q.ask.n.t.val):=
    point.congr (fun q=>congrArg tally (mode_number (exponent three q.job) q.point.val).symm)
  exact (given.both (dataFile.both mode)).both (((constant S []).both rd.second.first).both rd.second.second)

theorem one_count : ∃L:Files.Word→Bool,Nonempty (CountingLanguage.OneCount L) ∧
    ∀q:Address δ three,L q.compact=q.ask.answer := by
  obtain ⟨Z,mem,make,finish,_⟩:=Physical.Bounded.Ask.one_count three
  let s:=compact (δ:=δ) (three:=three)
  let query:=Physical.Bounded.Ask.query∘(ask (δ:=δ) (three:=three))
  let out:=Physical.Bounded.Ask.answer∘(ask (δ:=δ) (three:=three))
  have build : Prints s query:=expanded.then_ (make.reindex ask)
  let r:=fun q:Address δ three=>pair (s q) (Fields.natField (Z (Fields.word (query q))))
  have read : Prints r (fun q=>[out q]):=
    (((copy r).first.then_ expanded).both (copy r).second).then_ (finish.reindex ask)
  exact CountingLanguage.from_exact s query out Z mem build read
end Address
end Paper7.OrdinaryMenuPublic.Boundary.Literal.Original
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.Original.Address.bounds
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.Original.Address.expanded
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.Original.Address.one_count
