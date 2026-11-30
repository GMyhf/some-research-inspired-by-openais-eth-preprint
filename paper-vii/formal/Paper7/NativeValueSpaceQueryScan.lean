import Paper7.NativeValueSpaceTransition

/-! An oracle word is reconstructed by reading the presence and data
tracks at the absolute query positions through the first blank. The
finite time cap is taken from the actual machine clock. -/
noncomputable section
namespace Paper7.NativeValueOracle.SpaceWindow
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation
  Relativized MainUniform Numbers ScanTests
set_option maxHeartbeats 900000
attribute [local irreducible] Prints Computes
structure Timed (q k:ℕ) where
  w:Window q k
  time:ℕ
  fits:time≤w.radius
def Timed.file (p:Timed q k):Files.Word:=pair (tally p.time) p.w.file
abbrev Col (q k:ℕ):=(p:Timed q k)×Fin p.time
def Col.val (p:Col q k):BoundedSpace.Pos p.1.w.radius:=
  ⟨p.1.w.radius+p.2.val,by have:=p.1.fits;have:=p.2.isLt;omega⟩
def Col.input (p:Col q k):Files.Word:=pair p.1.file (tally p.2.val)
def Timed.cell (p:Timed q k) (t:Fin k) (b:Fin 2) (i:Fin p.time):Bool:=p.w.tracks t b (Col.val ⟨p,i⟩)
theorem query_bit (t:Fin k) (b:Fin 2):Prints Col.input (fun p:Col q k=>[p.1.cell t b p.2]):=by
  let s:=@Col.input q k
  let view:=fun p:Col q k=>p.1.w
  have full:Prints s (fun p=>(view p).file):=(copy s).first.second
  have address:Numbers.N s (fun p:Col q k=>(Col.val p).val):=plus full.first.computes (copy s).second.computes
  exact ProbeRow.bitAt s (fun p=>posCount (view p)) (fun p=>(view p).tracks t b) Col.val
    (full.then_ ((track t b).reindex view)) (Capped.totalize address)

def Timed.clean (p:Timed q k) (t:Fin k) (i:Fin p.time):Prop:=∀j:Fin (i.val+1),
  p.cell t 1 ⟨j.val,by have:=i.isLt;have:=j.isLt;omega⟩=true
instance (p:Timed q k) (t:Fin k) (i:Fin p.time):Decidable (p.clean t i):=by unfold Timed.clean;infer_instance
def chunk (t:Fin k) (p:Col q k):Files.Word:=if p.1.clean t p.2 then [p.1.cell t 0 p.2] else []
def Timed.word (p:Timed q k) (t:Fin k):Files.Word:=(List.finRange p.time).flatMap (fun i=>chunk t ⟨p,i⟩)

theorem clean_file (t:Fin k):Prints Col.input (fun p:Col q k=>[decide (p.1.clean t p.2)]):=by
  let s:=@Col.input q k
  let n:=fun p:Col q k=>p.2.val+1
  let point:=(fun (p:Col q k) (j:Fin (n p))=> (⟨j.val,Nat.lt_of_le_of_lt (Nat.le_of_lt_succ (show j.val<p.2.val+1 from j.isLt)) p.2.isLt⟩:Fin p.1.time))
  let f:=fun (p:Col q k) (j:Fin (n p))=>p.1.cell t 1 (point p j)
  let sub:((p:Col q k)×Fin (n p))→Col q k:=fun v=>⟨v.1.1,point v.1 v.2⟩
  let raw:=fun v:Σp:Col q k,Fin (n p)=>pair (s v.1) (tally v.2.val)
  have ask:Prints raw (Col.input∘sub):=(copy raw).first.first.both (copy raw).second
  have item:Prints raw (fun v=>[f v.1 v.2]):=ask.then_ ((query_bit t 1).reindex sub)
  exact Capped.totalize (every s n f (plus (copy s).second.computes (const s 1)) item.computes)

theorem word_file (t:Fin k):Prints Timed.file (fun p:Timed q k=>p.word t):=by
  apply ChoiceGrid.collect Timed.file Timed.time (fun p i=>chunk t ⟨p,i⟩) (copy _).first
  apply (MaskFile.choose (clean_file t) (query_bit t 0) (constant Col.input [])).congr
  intro z;simp only [chunk,decide_eq_true_eq]

def scan (mark data:ℕ→Bool) (j:ℕ):ℕ→Files.Word
  | 0=>[]
  | n+1=>if mark j then data j::scan mark data (j+1) n else []
theorem scan_succ (mark data:ℕ→Bool) (j n:ℕ):scan mark data j (n+1)=scan mark data j n++
    (if ∀i:Fin (n+1),mark (j+i.val)=true then [data (j+n)] else []):=by
  induction n generalizing j with
  | zero=>simp [scan]
  | succ n ih=>
    let all_:=∀i:Fin (n+2),mark (j+i.val)=true
    have split:all_ ↔ mark j=true ∧ ∀i:Fin (n+1),mark ((j+1)+i.val)=true:=by
      constructor
      · intro h;refine ⟨by simpa only [Fin.val_zero,Nat.add_zero] using h 0,fun i=>?_⟩
        simpa only [Fin.val_succ,Nat.add_assoc,Nat.add_comm 1] using h i.succ
      · rintro ⟨m,h⟩ i;refine Fin.cases (by simpa using m) (fun l=>?_) i
        simpa only [Fin.val_succ,Nat.add_assoc,Nat.add_comm 1] using h l
    change (if mark j then data j::scan mark data (j+1) (n+1) else [])=
      (if mark j then data j::scan mark data (j+1) n else [])++(if all_ then [data (j+(n+1))] else [])
    by_cases m:mark j=true
    · have rule:all_ ↔ ∀i:Fin (n+1),mark ((j+1)+i.val)=true:=split.trans (and_iff_right m)
      simp only [m,if_true,rule,ih,List.cons_append,Nat.add_assoc,Nat.add_comm 1]
    · have fails:¬all_:=fun h=>m (split.mp h).1
      simp [m,fails]

end Paper7.NativeValueOracle.SpaceWindow
