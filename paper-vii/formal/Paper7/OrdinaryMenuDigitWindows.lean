import Paper7.OrdinaryMenuSigmaFiles
import Paper7.NativeDfsNumberedField
import Paper7.NativeDfsPointScan
import Paper7.GlobalLayoutCatalogWriter

/-! Address the variable-length high interval of every probe coordinate
in one nonadaptive list. The decoder rebuilds each complete coordinate
from the answers to that same list and its known low zeroes. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.DigitWindows
open NormalBarrier.QuotientRecovery
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical MainUniform.Numbers
open NativeBinary NativeDfsLeaf
open scoped Classical BigOperators
attribute [local irreducible] Prints Computes
structure Shape (X:Type) where
  source : X→Files.Word
  nodes : X→ℕ
  probes : At nodes→ℕ
  basis : X→ℕ
  cut : X→ℕ
  width : At nodes→ℕ
  nonempty : ∀x,0<basis x
namespace Shape
variable {X:Type} (s:Shape X)
abbrev Point := At s.nodes
abbrev Probe := At s.probes
abbrev Coord := At (fun q:s.Probe=>s.basis q.1.1)
abbrev Bit := At (fun q:s.Coord=>s.width q.1.1)
def point := indexed s.source s.nodes
def probe := indexed s.point s.probes
def high (q:s.Point) := s.width q-s.cut q.1
def slots (q:s.Point) := s.probes q*s.basis q.1*s.high q
def per (x:X) (i:Fin (s.nodes x)) := s.slots ⟨x,i⟩
def volume (x:X) := ∑i,s.per x i
abbrev Group := At s.slots
abbrev Serial := At s.volume
def group := indexed s.point s.slots
def serial := indexed s.source s.volume
def atSerial (q:s.Serial) : s.Group :=
  let p:=SigmaFiles.unpack s.nodes s.per q
  ⟨⟨q.1,p.1⟩,p.2⟩
def atGroup (q:s.Group) : s.Serial := ⟨q.1.1,SigmaFiles.pos s.nodes s.per q⟩
theorem back (q:s.Group) : s.atSerial (s.atGroup q)=q := by
  rcases q with ⟨⟨x,i⟩,k⟩
  let p:((j:Fin (s.nodes x))×Fin (s.per x j)):=⟨i,k⟩
  let rebuild:((j:Fin (s.nodes x))×Fin (s.per x j))→s.Group:=fun v=>⟨⟨x,v.1⟩,v.2⟩
  exact congrArg rebuild ((finSigmaFinEquiv (n:=s.per x)).symm_apply_apply p)
def split (q:s.Group) : Fin (s.probes q.1*s.basis q.1.1)×Fin (s.high q.1) :=
  finProdFinEquiv.symm q.2
def row (q:s.Group) : Fin (s.probes q.1)×Fin (s.basis q.1.1) :=
  finProdFinEquiv.symm (s.split q).1
def coordinate (q:s.Group) : s.Coord := ⟨⟨q.1,(s.row q).1⟩,(s.row q).2⟩
def digit (q:s.Group) : Fin (s.width q.1) :=
  ⟨(s.split q).2.val+s.cut q.1.1,by
    have h:=(s.split q).2.isLt
    change _<s.width q.1-s.cut q.1.1 at h
    omega⟩
def low (q:s.Bit) := decide (q.2.val<s.cut q.1.1.1.1)
abbrev Upper := {q:s.Bit//s.low q=false}
def member (z:s.Upper) : s.Group :=
  let q:=z.val
  have h:s.cut q.1.1.1.1≤q.2.val:=Nat.le_of_not_gt (of_decide_eq_false z.property)
  let n:Fin (s.high q.1.1.1):=⟨q.2.val-s.cut q.1.1.1.1,by
    have d:q.2.val<s.width q.1.1.1:=q.2.isLt
    exact Nat.sub_lt_sub_right h d⟩
  ⟨q.1.1.1,finProdFinEquiv (finProdFinEquiv (q.1.1.2,q.1.2),n)⟩
theorem picked (z:s.Upper) : s.coordinate (s.member z)=z.val.1 := by
  rcases z with ⟨⟨⟨⟨p,j⟩,b⟩,i⟩,h⟩
  let n:Fin (s.high p):=⟨i.val-s.cut p.1,Nat.sub_lt_sub_right
    (show s.cut p.1 ≤ i.val from Nat.le_of_not_gt (of_decide_eq_false h)) i.isLt⟩
  let k:Fin (s.probes p)×Fin (s.basis p.1):=(j,b)
  let outer:=finProdFinEquiv (m:=s.probes p*s.basis p.1) (n:=s.high p)
  let inner:=finProdFinEquiv (m:=s.probes p) (n:=s.basis p.1)
  let lift_:(Fin (s.probes p)×Fin (s.basis p.1))→s.Coord:=fun v=>⟨⟨p,v.1⟩,v.2⟩
  exact congrArg lift_ ((congrArg (fun v=>inner.symm v.1) (outer.symm_apply_apply (inner k,n))).trans
    (inner.symm_apply_apply k))
theorem pos (z:s.Upper) : (s.digit (s.member z)).val=z.val.2.val := by
  simp only [digit,split,member,Equiv.symm_apply_apply]
  have h:=of_decide_eq_false z.property
  change ¬_<_ at h
  omega
theorem location (z:s.Upper) : (⟨s.coordinate (s.member z),s.digit (s.member z)⟩:s.Bit)=z.val := by
  apply Sigma.ext (s.picked z)
  exact (Fin.heq_ext_iff (congrArg (fun q:s.Coord=>s.width q.1.1) (s.picked z))).mpr (s.pos z)
def asks {A:Type} (f:s.Group→A) (x:X) := List.ofFn (fun i=>f (s.atSerial ⟨x,i⟩))
structure Programs where
  nodes : Num s.source s.nodes
  probes : Num s.point s.probes
  basis : Num s.source s.basis
  cut : Num s.source s.cut
  width : Num s.point s.width
variable {s} (p:s.Programs)
namespace Programs
include p
theorem high_file : Num s.point s.high := Capped.totalize
  (minus p.width.computes ((copy s.point).first.then_ (p.cut.reindex Sigma.fst)).computes)
theorem slots_file : Num s.point s.slots := Capped.totalize (mul
  (mul p.probes.computes ((copy s.point).first.then_ (p.basis.reindex Sigma.fst)).computes) p.high_file.computes)
theorem total : Num s.source s.volume := SigmaFiles.total s.source s.nodes s.per p.nodes p.slots_file
theorem current : Prints s.serial (s.group∘s.atSerial) := by
  let i:=SigmaFiles.decode s.source s.nodes s.per p.nodes p.slots_file true
  let k:=SigmaFiles.decode s.source s.nodes s.per p.nodes p.slots_file false
  exact ((copy s.serial).first.both i).both k
theorem parts : Num s.group (fun q=>(s.row q).1.val) ∧ Num s.group (fun q=>(s.row q).2.val) ∧
    Num s.group (fun q=>(s.digit q).val) := by
  let r:=copy s.group
  let W:=r.first.then_ (p.high_file.reindex Sigma.fst)
  let B:=r.first.first.then_ (p.basis.reindex (fun q:s.Group=>q.1.1))
  let h:=fun q:s.Group=>Nat.zero_lt_of_lt (s.split q).2.isLt
  let b:=fun q:s.Group=>s.nonempty q.1.1
  let v:=quot r.second.computes W.computes h
  let o:=rem_ r.second.computes W.computes h
  let cut:=r.first.first.then_ (p.cut.reindex (fun q:s.Group=>q.1.1))
  exact ⟨Capped.totalize (quot v B.computes b),Capped.totalize (rem_ v B.computes b),
    Capped.totalize (plus o cut.computes)⟩
theorem questions (f:s.Group→Files.Word) (file:Prints s.group f) :
    Prints s.source (fun x=>FoldFiles.frames (s.asks f x)) :=
  GlobalLayout.CatalogWriter.frames (fun x i=>f (s.atSerial ⟨x,i⟩)) p.total (p.current.then_ (file.reindex s.atSerial))
end Programs

variable (s) (replies:s.Group→Bool)
def medium (x:X) := pair (s.source x) (s.asks replies x)
def midPoint := indexed (s.medium replies) s.nodes
def midProbe := indexed (s.midPoint replies) s.probes
def midCoord := indexed (s.midProbe replies) (fun q:s.Probe=>s.basis q.1.1)
def midBit := indexed (s.midCoord replies) (fun q:s.Coord=>s.width q.1.1)
theorem barePoint : Prints (s.midPoint replies) s.point := (copy _).first.first.both (copy _).second
theorem bareProbe : Prints (s.midProbe replies) s.probe :=
  ((copy _).first.then_ ((s.barePoint replies).reindex Sigma.fst)).both (copy _).second
variable {s} (p:s.Programs)
include p
theorem Programs.within : Prints (s.midBit replies∘Subtype.val) (s.group∘s.member) := by
  let r:=copy (s.midBit replies)
  let shape:=r.first.first.first.then_ ((s.barePoint replies).reindex (fun q:s.Bit=>q.1.1.1))
  let job:=fun q:s.Bit=>q.1.1.1.1
  let cut:=r.first.first.first.first.first.then_ (p.cut.reindex job)
  let b:=r.first.first.first.first.first.then_ (p.basis.reindex job)
  let w:=shape.then_ (p.high_file.reindex (fun q:s.Bit=>q.1.1.1))
  let inner:=plus r.first.second.computes (mul b.computes r.first.first.second.computes)
  let addr:=Capped.totalize (plus (minus r.second.computes cut.computes) (mul w.computes inner))
  exact (shape.both addr).reindex Subtype.val
theorem Programs.read (bits:s.Bit→Bool)
    (zero:∀q:s.Bit,q.2.val<s.cut q.1.1.1.1→bits q=false)
    (yes:∀q:s.Upper,replies (s.member q)=bits q.val) : Flag (s.midBit replies) bits := by
  let S:=s.midBit replies
  let r:=copy S
  let cut:=r.first.first.first.first.first.then_ (p.cut.reindex (fun q:s.Bit=>q.1.1.1.1))
  let comparison:=Capped.totalize (lt_ r.second.computes cut.computes)
  apply chooseOn S _ s.low comparison
  · exact (constant _ [false]).congr (fun q=>congrArg (fun v:Bool=>[v]) (zero q.val (of_decide_eq_true q.property)).symm)
  · let home:=fun q:s.Upper=>q.val.1.1.1.1
    let addr:=(p.within replies).then_ ((SigmaFiles.address s.source s.nodes s.per p.slots_file).reindex s.member)
    have data : Prints (S∘Subtype.val) (s.asks replies∘home):=r.first.first.first.first.second.reindex Subtype.val
    apply (at_bit data addr).congr
    intro q
    apply congrArg (fun v:Bool=>[v])
    let k:=s.atGroup (s.member q)
    change ((List.ofFn (fun i:Fin (s.volume (home q))=>replies (s.atSerial ⟨home q,i⟩)))[k.2.val]?).getD false=_
    rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using k.2.isLt),List.getElem_ofFn]
    change replies (s.atSerial (s.atGroup (s.member q)))=_
    rw [s.back]
    exact yes q
end Shape
end Paper7.OrdinaryMenuPublic.DigitWindows
#print axioms Paper7.OrdinaryMenuPublic.DigitWindows.Shape.Programs.questions
#print axioms Paper7.OrdinaryMenuPublic.DigitWindows.Shape.Programs.read
