import SharpFlowerBitmapRoundtrip

noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files Paper7.NativeDfsControl.Routines
open Paper7.NativeDfsControl.Exchange.Controller
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages

structure AnyCompact where
  n : ℕ
  raw : List (Finset (Fin n))

namespace AnyCompact

def atoms (x : AnyCompact) (h : x.raw≠[]) : NormInput :=
  ⟨x.n,x.raw,Nat.pos_of_ne_zero (fun z=>h (List.length_eq_zero_iff.mp z))⟩

def normal (x : AnyCompact) : List (Finset (Fin x.n)) :=
  if h:x.raw=[] then [] else let q:=x.atoms h; q.acc q.rows.length

def src (x : AnyCompact) : Word := records x.raw
def out (x : AnyCompact) : Word := records x.normal

theorem semantic (x : AnyCompact) :
    x.normal.Nodup ∧ ∀ C, C∈x.normal ↔ C∈x.raw ∧ ∀ D∈x.raw, ¬D ⊂ C := by
  by_cases h:x.raw=[]
  · simp [normal,h]
  · rw [normal,dif_neg h]
    exact ⟨(x.atoms h).nodup_acc _ le_rfl,fun C=>(x.atoms h).exact_minimal C⟩

private theorem marker : Prints src (fun x=>x.raw.isEmpty::x.src) := by
  have bit : Prints src (fun x=>[x.raw.isEmpty]) := by
    apply ((copy src).ifEmpty (constant src [true]) (constant src [false])).congr
    intro x
    unfold src
    cases x.raw with
    | nil=>rfl
    | cons A As=>
      change (if (Fields.unary (bits A).length ++ (bits A ++ records As)).length=0 then [true] else [false]) = _
      simp [Fields.unary]
  exact bit.append (copy src)

theorem actual :
    ∃ Z : Routine, ∃ C c A a : ℕ, ∃ T W : AnyCompact→ℕ,
      ∀ x : AnyCompact,
        let P := C*(x.src.length+1)^c
        let Q := A*(x.src.length+1)^a
        ∃ u≤P+1+Q+T x, Z.takes x.src x.out u (max P (Q+W x)) := by
  obtain ⟨D,d,C,c,K,e,time,radius,go⟩ := actual_normalize_rows
  let live : Routine := ⟨D,d⟩
  obtain ⟨E,j,H,h,empty⟩ := (constant src []).returns
  let zero_ : Routine := ⟨E,j⟩
  have inhabited (x : AnyCompact) : ∃ t W, (if x.raw.isEmpty then zero_ else live).takes x.src x.out t W := by
    by_cases h:x.raw=[]
    · have b : x.raw.isEmpty=true := by simp [h]
      rw [if_pos b]
      obtain ⟨t,_,ret⟩ := empty x
      exact ⟨t,t,by simpa only [Routine.takes,out,normal,dif_pos h,records] using ret⟩
    · have b : ¬x.raw.isEmpty=true := fun b=>h (List.isEmpty_iff.mp b)
      rw [if_neg b]
      obtain ⟨t,_,ret⟩ := go (x.atoms h)
      exact ⟨t,_,by simpa only [Routine.takes,out,normal,dif_neg h] using ret⟩
  choose T W ret using inhabited
  obtain ⟨R,A,a,way⟩ := marked live zero_
  obtain ⟨Z,o,C,c,tag⟩ := forward marker R.device R.out
  refine ⟨⟨Z,o⟩,C,c,A,a,T,W,?_⟩
  intro x
  obtain ⟨t,ht,res⟩ := way x.raw.isEmpty x.src x.out (T x) (W x) (ret x)
  obtain ⟨u,hu,done_⟩ := tag x (Fields.word x.out) t _ res
  exact ⟨u,by omega,done_⟩
end AnyCompact

namespace ReverseBitmap
variable {k : ℕ}
def compact (x : ReverseBitmap k) : Word := pair (tally x.slots) x.bitmap
def rawRows (x : ReverseBitmap k) : AnyCompact := ⟨x.slots,x.acc x.bitmap.length⟩
def output (x : ReverseBitmap k) : Word := x.rawRows.out

private theorem boot (k : ℕ) :
    Prints (compact (k:=k)) (fun x=>x.state 0) := by
  let s := compact (k:=k)
  have n : Prints s (fun x=>tally x.slots) := fst_ _ _
  have bytes : Prints s (fun x=>x.bitmap) := snd_ _ _
  exact ((constant s (tally 0)).both n).both (bytes.both (constant s []))

private theorem readback (k : ℕ) :
    Prints (fun x : ReverseBitmap k=>pair (x.state x.bitmap.length) x.compact)
      (fun x=>x.rawRows.src) := by
  have s : Prints (fun x : ReverseBitmap k=>pair (x.state x.bitmap.length) x.compact)
      (fun x=>x.state x.bitmap.length) := fst_ _ _
  exact s.second.second

/-- Actual inverse compacting transducer: every true source alias is
processed before real containment-minimalization and dedup. No alias
lane is assumed absent or discarded by an uncharged lookup. -/
theorem actual_compact (k : ℕ) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ T W : ReverseBitmap k→ℕ,
      ∀ x : ReverseBitmap k,
        ∃ u≤T x, FileCall.Returns Z o (Fields.word x.compact) (Fields.word x.output) u (W x) := by
  obtain ⟨D,d,A,a,K,e,go⟩ := actual_reverse_raw k
  obtain ⟨P,p,C,c,q⟩ := callback (boot k) (readback k) D d
  obtain ⟨R,B,b,H,h,T,W,g⟩ := AnyCompact.actual
  let budget (x : ReverseBitmap k) :=
    C*(x.compact.length+(x.state x.bitmap.length).length+1)^c+
      K*((x.state 0).length+(x.state x.bitmap.length).length+1)^e+
      spent x.state (fun j=>A*((false::x.state j).length+1)^a) x.bitmap.length
  let cap (x : ReverseBitmap k) :=
    C*(x.compact.length+(x.state x.bitmap.length).length+1)^c+
      max (K*((x.state 0).length+(x.state x.bitmap.length).length+1)^e)
        (spaceAt x.state (fun j=>A*((false::x.state j).length+1)^a) x.bitmap.length)
  let rest (x : ReverseBitmap k) :=
    B*(x.rawRows.src.length+1)^b+1+H*(x.rawRows.src.length+1)^h+T x.rawRows
  let room (x : ReverseBitmap k) :=
    max (B*(x.rawRows.src.length+1)^b) (H*(x.rawRows.src.length+1)^h+W x.rawRows)
  refine ⟨call P p R.device,slot p R.out,fun x=>budget x+1+rest x,fun x=>max (cap x) (room x),?_⟩
  intro x
  obtain ⟨u,hu,ret⟩ := go x
  obtain ⟨v,hv,left_⟩ := q x u _ ret
  obtain ⟨r,hr,right_⟩ := g x.rawRows
  obtain ⟨s,hs,res⟩ := FileCall.executed P p R.device R.out _ _ _ v r _ _ left_ right_
  refine ⟨s,?_,res⟩
  change r≤rest x at hr
  change v≤C*(x.compact.length+(x.state x.bitmap.length).length+1)^c+u at hv
  change u≤K*((x.state 0).length+(x.state x.bitmap.length).length+1)^e+
    spent x.state (fun j=>A*((false::x.state j).length+1)^a) x.bitmap.length at hu
  change s≤budget x+1+rest x
  dsimp only [budget]
  omega
end ReverseBitmap

theorem AnyBitmap.compact_roundtrip {k : ℕ} (x : AnyBitmap k)
    (wide : ∀ C∈x.rows, (C : Finset (Fin x.slots)).card≤k)
    (reduced : ∀ C∈x.rows, ∀ D∈x.rows, ¬D ⊂ C) :
    x.reverseRaw.rawRows.normal.Nodup ∧
    ∀ C : Finset (Fin x.slots), C∈x.reverseRaw.rawRows.normal ↔ C∈x.rows := by
  have m := x.reverseRaw.rawRows.semantic
  refine ⟨m.1,?_⟩
  intro C
  rw [m.2 C]
  constructor
  · intro h
    exact (x.reverse_image wide C).mp h.1
  · intro h
    refine ⟨(x.reverse_image wide C).mpr h,?_⟩
    intro D hd
    exact reduced C h D ((x.reverse_image wide D).mp hd)

#print axioms AnyBitmap.compact_roundtrip
#print axioms ReverseBitmap.actual_compact
end ETHSharpOuter.SparseDfs.Flower
