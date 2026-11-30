import Paper7.OrdinaryMenuRootGrid
import Paper7.OrdinaryMenuSingleDigit
import Paper7.OrdinaryMenuDigitFiles

/-! Enumerate retained roots directly from the public congruence test.
At its ordinal each root supplies its genuine tapered width and the number
of complete probes through the same saved root's numerical point program. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.RootJob
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical MainUniform.Numbers
open NativeDfsSchedule NativeDfsActive NativeDfsActive.History NativeDfsLagrange.Original OrdinaryMenuDecode
open NativePhysicalSlots NativePublicNumbers PermissionModulusSchedule
open scoped Classical
attribute [local irreducible] Prints Computes PermissionModulusLift.lifted
variable {δ:ℕ} (three:3≤δ)
def widthA(j:RootJob δ):ℕ:=(j.rootSite three).a
def widthU(j:RootJob δ):ℕ:=(j.parent three).u
def universe_(j:RootJob δ):ℕ:=2^(widthA three j+1)
def allowed(j:RootJob δ):Fin (universe_ three j)→Bool:=Point.Menu.keep (widthA three j) (widthU three j)
def many(j:RootJob δ):ℕ:=(Point.Menu.listed (widthA three j) (widthU three j)).length
abbrev Place:=At (many (δ:=δ) three)
def pointFile:=indexed (raw (δ:=δ)) (many three)
def point (q:Place three):=(Point.Menu.order (widthA three q.1) (widthU three q.1)) q.2
def nodeAt (q:Place three):NodePoint:=⟨q.1.parent three,point three q⟩

theorem stepA:Num (raw (δ:=δ)) (fun j=>2^widthA three j):=by
  apply (length_file.reindex (fun j:RootJob δ=>j.l.p)).congr
  intro j
  change tally (2^ar j.l.p)=tally (2^(j.rootSite three).a)
  rw [j.exponent three]

theorem stepU:Num (raw (δ:=δ)) (fun j=>2^widthU three j):=by
  let u:=fun p:Formula=>lam p/131072
  have nu:Num source u:=Capped.totalize (quot clock_.computes (const source 131072) (fun _=>by decide))
  apply ((pow_ u nu (fun p=>Nat.div_le_self _ _)).reindex (fun j:RootJob δ=>j.l.p)).congr
  intro j
  change tally (2^(lam j.l.p/131072))=tally (2^(j.parent three).u)
  rw [j.depth_ three]

theorem universe_file:Num (raw (δ:=δ)) (universe_ three):=by
  apply (Capped.totalize (mul (stepA three).computes (const raw 2))).congr
  intro j;rw [universe_,pow_succ]

theorem mask_file:Prints (raw (δ:=δ)) (fun j=>List.ofFn (allowed three j)):=by
  let n:=universe_ (δ:=δ) three
  let S:=indexed raw n
  have d:=((copy S).first.then_ ((stepU three).reindex Sigma.fst)).computes
  have c:=((copy S).first.then_ ((stepA three).reindex Sigma.fst)).computes
  let nz:=fun q:At n=>Nat.two_pow_pos (widthU three q.1)
  let test:=Capped.totalize (equals (rem_ (copy S).second.computes d nz) (rem_ c d nz))
  apply vector raw n (allowed three) (universe_file three)
  apply (NativeDfsLeaf.MaskFile.choose test (constant S [false]) (constant S [true])).congr
  intro q;change (if decide (_=_) then [false] else [true])=[decide (_≠_)]
  split <;>simp_all

theorem cardinal_:Num (raw (δ:=δ)) (many three):=
  MaskFiles.cardinal (allowed three) (universe_file three) (mask_file three)

theorem point_number:Num (pointFile (δ:=δ) three) (fun q=>(point three q).val.val):=by
  let S:=pointFile (δ:=δ) three
  let f:=fun q:Place three=>q.1
  have n:=((copy S).first.then_ ((universe_file three).reindex f))
  have m:=((copy S).first.then_ ((mask_file three).reindex f))
  apply (MaskFiles.locate (fun q:Place three=>allowed three q.1) n m Sigma.snd (copy S).second).congr
  intro q;apply congrArg tally
  exact (Point.Menu.val_slot ((Point.Menu.listed _ _).get q.2)).symm

theorem node_header:Prints (pointFile (δ:=δ) three) (fun p=>(nodeAt three p).file):=
  ((copy _).first.then_ ((parent_file three).reindex Sigma.fst)).both (point_number three)

def probes(q:Place (δ:=δ) three):ℕ:=(nodeAt three q).sheet 8
def nominal(q:Place (δ:=δ) three):ℕ:=(nodeAt three q).sheet 7
theorem probes_file:Num (pointFile (δ:=δ) three) (probes three):=
  (node_header three).then_ ((NodePoint.field 8).reindex (nodeAt three))
theorem nominal_file:Num (pointFile (δ:=δ) three) (nominal three):=
  (node_header three).then_ ((NodePoint.field 7).reindex (nodeAt three))
abbrev SiteProbe:=At (probes (δ:=δ) three)
def siteProbe:=indexed (pointFile (δ:=δ) three) (probes three)
def ticket(q:SiteProbe three):q.1.1.Ticket three:=⟨point three q.1,q.2⟩
def sample_(q:SiteProbe (δ:=δ) three):=q.1.1.native three (ticket three q)
theorem mode_val {k l:ℕ}(h:k=l)(t:FinitePrecision.Word (k+1)):(mode h t).val=t.val:=by subst l;rfl
theorem sample_file:Prints (siteProbe (δ:=δ) three) (fun q=>(sample_ three q).native.src):=by
  let S:=siteProbe (δ:=δ) three
  let prep:=fun q:SiteProbe three=>q.1.1.probeData three (ticket three q)
  let source_:=((copy S).first.first)
  have head:Prints S (fun q=>(prep q).source):=by
    apply tuple_written S (fun q=>(prep q).v)
    intro i;fin_cases i
    · exact source_.then_ (measure.reindex (fun q:SiteProbe three=>q.1.1.l))
    · exact (copy S).first.then_ ((nominal_file three).reindex Sigma.fst)
    · exact constant S (tally 1)
    · exact (copy S).second
  apply source_.both (head.both ?_)
  apply ((copy S).first.then_ ((point_number three).reindex Sigma.fst)).congr
  intro q;exact congrArg tally (mode_val _ _).symm
end Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.RootJob
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.RootJob.sample_file
