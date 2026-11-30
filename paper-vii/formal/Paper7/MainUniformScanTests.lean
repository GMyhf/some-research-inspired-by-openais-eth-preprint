import Paper7.MainUniformMeasurementEncoding
import Paper7.MainUniformFilterFirst

/-! Ordinary tests of every group coordinate. The inclusion condition used
here is the original fixed-bit predicate of the second pass. -/
noncomputable section
namespace Paper7.MainUniform.ScanTests
open NativeDfsControl NativeDfsControl.Files Numbers Labels ScanLayout FilterRank ScanEntries
open MeasurementFiles Characters MeasurementVector Scope MainMeasurements MainGroups

theorem every {α:Type} (s:α→Word) (n:α→ℕ) (f:(x:α)→Fin (n x)→Bool) (size:N s n)
    (item:Computes (fun z:Σx,Fin (n x)=>pair (s z.1) (tally z.2.val)) (fun z=>[f z.1 z.2])):
    Computes s (fun x=>[decide (∀i,f x i=true)]):=by
  let b:=fun x=>decide (0<n x)
  apply PermissionBridgeOrdinary.cases_file s _ b (lt_ (const s 0) size)
  · apply (constant _ [true]).computes.congr;intro x
    have nz:n x.val=0:=Nat.eq_zero_of_not_pos (of_decide_eq_false x.property)
    have no:IsEmpty (Fin (n x.val)):=by rw [nz];infer_instance
    simp only [Function.comp_apply,IsEmpty.forall_iff,decide_true]
  · let X:={x:α//b x=true};let v:X→α:=Subtype.val
    let rows:=fun z:Σx:X,Fin (n x.val)=>pair (s z.1.val) (tally z.2.val)
    let r:=fun z:Σx:X,Fin (n x.val)=>(⟨z.1.val,z.2⟩:Σa,Fin (n a))
    have flags:Computes rows (fun z=>[!f z.1.val z.2]):=by
      apply (Loops.choose (item.reindex r) (constant rows [false]).computes (constant rows [true]).computes).congr
      intro z;dsimp only [r];cases f z.1.val z.2 <;>rfl
    let live (x:X):0<n x.val:=of_decide_eq_true x.property
    have mask:=physical_bits (s∘v) (n∘v) (fun x i=> !f x.val i) live (size.reindex v) flags
    have count:=amount (s∘v) (n∘v) (fun x i=> !f x.val i) (size.reindex v) mask
    apply (equals count (const (s∘v) 0)).congr;intro x
    simp only [Function.comp_apply,active,Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem,Finset.mem_filter,
      Finset.mem_univ,true_and,Bool.not_eq_true',Bool.not_eq_false];rfl

structure Group where
  c : Scope.Bounded
  lo : ℕ
  k : ℕ
  t : Fin c.Q
  g : Fin c.r
  E : Finset (Fin c.V)
  target : Word
namespace Group
def h (p:Group):ℕ:=(members p.c p.t p.g).card
def total (p:Group):ℕ:=2^p.h
def touched (p:Group):Word:=List.ofFn (fun v=>decide (v∈p.E))
def dims (p:Group):Fin 4→ℕ:=![p.lo,p.k,p.t.val,p.g.val]
def input (p:Group):Word:=pair p.c.raw (pair (tuple p.dims) (pair p.touched p.target))
def padded (p:Group):Word:=pair (tally p.total) p.input
def assignment (p:Group) (i:Fin p.total):=subset p.h i
def query (p:Group) (i:Fin p.total):MeasurementVector.Query:=⟨p.c,p.lo,p.k,p.t,p.g,p.assignment i⟩
def hit (p:Group) (i:Fin p.total):Bool:=decide ((p.query i).data=p.target)
def fixed_ (p:Group) (i:Fin p.total):Bool:=decide (p.assignment i∈fixed (layout p.c p.lo p.k p.t) p.E p.g)
def eligible (p:Group) (i:Fin p.total):Bool:=p.hit i && p.fixed_ i

theorem field_ (i:Fin 4):N input (fun p=>p.dims i):=(copy input).computes.second.first.then_ (tuple_field _ i).computes
theorem height:N input h:=size_ input Group.c (copy input).computes.first Group.t Group.g (field_ 2) (field_ 3)

abbrev Item:=Σp:Group,Fin p.total
def src (z:Item):Word:=pair z.1.padded (tally z.2.val)
theorem old:Computes src (input∘Sigma.fst):=(copy src).computes.first.second
theorem ix:N src (fun z=>z.2.val):=(copy src).computes.second
theorem localMask:Computes src (fun z=>(z.1.query z.2).mask):=by
  have sz:=old.then_ (height.reindex Sigma.fst)
  apply (Words.nat_word src (h∘Sigma.fst) (fun z=>z.2.val) (fun z=>z.2.isLt) sz ix).congr
  intro z;simp only [Function.comp_apply,Int.cast_natCast,NativeBinary.encode_cast,NativeBinary.low_digits,MeasurementVector.Query.mask,query,assignment,
    subset,Finset.mem_filter,Finset.mem_univ,true_and,Bool.decide_coe];rfl

theorem queryFile:Computes src (fun z=>(z.1.query z.2).file):=old.first.both (old.second.first.both localMask)
theorem hits:Computes src (fun z=>[z.1.hit z.2]):=equal_ (queryFile.then_ (MeasurementVector.Query.computed.reindex (fun z:Item=>z.1.query z.2))) old.second.second.second

theorem fixing:Computes src (fun z=>[z.1.fixed_ z.2]):=by
  let v:=fun z:Σa:Item,Fin a.1.h=>z.1.1
  let row:=fun z:Σa:Item,Fin a.1.h=>pair (src z.1) (tally z.2.val)
  have prev:Computes row (src∘Sigma.fst):=(copy row).computes.first
  have base:=prev.then_ (old.reindex Sigma.fst)
  have i:N row (fun z=>z.2.val):=(copy row).computes.second
  have num:=Input.arg row (fun z=>(v z).c.input) base.first 0
  have block_:=block_file row (fun z=>(v z).c.input) (fun z=>(v z).t) (fun z=>(v z).g) base.first
    (base.then_ ((field_ 2).reindex v)) (base.then_ ((field_ 3).reindex v))
  let name:=fun z:Σa:Item,Fin a.1.h=>coordinates (v z).c (v z).t ⟨(v z).g,z.2⟩
  have key:N row (fun z=>(name z).val):=select_ row (fun z=>(v z).c.V) (fun z=>block (v z).c.toSource (v z).t (v z).g) Sigma.snd num i block_
  have marked:=bit_ row (fun z=>(v z).c.V) (fun z u=>decide (u∈(v z).E)) name base.second.second.first key
  have own:=bit_ row (fun z=>(v z).h) (fun z u=>decide (u∈(v z).assignment z.1.2)) Sigma.snd (prev.then_ (localMask.reindex Sigma.fst)) i
  let test:=fun (z:Item) (u:Fin z.1.h)=>decide (coordinates z.1.c z.1.t ⟨z.1.g,u⟩∈z.1.E→u∈z.1.assignment z.2)
  have allowed:Computes row (fun z=>[test z.1 z.2]):=by
    apply (Loops.choose marked own (constant row [true]).computes).congr;intro z;dsimp only [test,name,v]
    simp only [decide_eq_true_eq];by_cases h:coordinates z.1.1.c z.1.1.t ⟨z.1.1.g,z.2⟩∈z.1.1.E <;>simp [h]
  apply (every src (fun z=>z.1.h) test (old.then_ (height.reindex Sigma.fst)) allowed).congr
  intro z;simp only [test,decide_eq_true_eq,fixed_,fixed,Finset.mem_filter,Finset.mem_univ,true_and]
  congr 2;apply propext;constructor
  · intro all u hu;exact all u (Finset.mem_filter.mp hu).2
  · intro all u hu;exact all (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩)
end Group
end Paper7.MainUniform.ScanTests
#print axioms Paper7.MainUniform.ScanTests.Group.hits
#print axioms Paper7.MainUniform.ScanTests.Group.fixing
