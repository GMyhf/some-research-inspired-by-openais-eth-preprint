import SharpFlowerFullBitmap

namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files Paper7.NativeDfsControl.Routines
open Paper7.NativeDfsControl.Exchange.Controller
open Paper7.NativePhysicalSlots.Stream
open Paper7.WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages

structure AnyBitmap (k : ℕ) where
  slots : ℕ
  rows : List (Finset (Fin slots))

namespace AnyBitmap
variable {k : ℕ}
def cap (x : AnyBitmap k) : ℕ := (x.slots+1)^k
def input (x : AnyBitmap k) : Word := pair (tally x.slots) (records x.rows)
def vector (x : AnyBitmap k) : Word := (List.range x.cap).map (fun j=>decide (heart k ⟨j,x.slots⟩∈x.rows))
def tagged_ (x : AnyBitmap k) : Word := x.rows.isEmpty::x.input

private theorem empty_flag (k : ℕ) : Prints (input (k:=k)) tagged_ := by
  let s := input (k:=k)
  have raw : Prints s (fun x=>records x.rows) := snd_ _ _
  have flag : Prints s (fun x=>[x.rows.isEmpty]) := by
    apply (raw.ifEmpty (constant s [true]) (constant s [false])).congr
    intro x
    cases x.rows with
    | nil=>rfl
    | cons C tail =>
      change (if (Fields.unary (bits C).length ++ (bits C ++ records tail)).length=0 then [true] else [false]) = _
      simp [Fields.unary]
  exact flag.append (copy s)

/-- Actual writing of all Q zero bits for an empty formula image,
including k=0 and zero literal slots. -/
theorem actual_zero_vector (k : ℕ) :
    Prints (fun x : {x : AnyBitmap k // x.rows=[]}=>x.1.input) (fun x=>x.1.vector) := by
  let s := fun x : {x : AnyBitmap k // x.rows=[]}=>x.1.input
  let v := fun x : {x : AnyBitmap k // x.rows=[]}=>fun _ : Fin 1=>x.1.slots
  let Q := positionPower ((Term.var 0).plus (.constant 1)) k
  let b := Q.plus (.constant 1)
  have f : Prints s (fun x=>tally x.1.slots) := fst_ _ _
  have req := Files.frame s (by decide : 1≤252) v (fun _=>[]) (fun _=>f) (constant s [])
  obtain ⟨D,o,g,A,e,clk,out⟩ := physical (by decide : 1≤252) (.empty : Family 1)
    (NativePhysicalSlots.Stream.many Q false) b (.constant 0)
  apply req.raw clk
  intro x
  have z := out (v x) [] (show 0<b.eval (v x) from Nat.succ_pos _)
  apply z.trans
  simp only [Family.rows]
  rw [many_ _ _ _ _ _ _ (show Q.eval (v x)≤b.eval (v x) from Nat.le_succ _)]
  rw [show Q.eval (v x)=x.1.cap by dsimp [Q,cap]; rw [position_power_eval];rfl]
  simp [vector,x.2]

/-- Actual forward exporter now covers both empty and nonempty compact
row files. Physically reads empty framing and enters only the selected
ordinary program. The empty branch genuinely writes every zero cell. -/
theorem actual_total_bitmap (k : ℕ) :
    ∃ Z : Routine, ∃ A a B b H h : ℕ, ∃ T W : AnyBitmap k→ℕ,
      (∀ x : AnyBitmap k, x.rows=[] → T x≤H*(x.input.length+1)^h ∧ W x=T x) ∧
      ∀ x : AnyBitmap k,
        let P := A*(x.input.length+1)^a
        let Q := B*(x.input.length+1)^b
        ∃ t≤P+1+Q+T x, Z.takes x.input x.vector t (max P (Q+W x)) := by
  classical
  obtain ⟨D,d,C,c,K,e,time,radius,run_⟩ := actual_bitmap_from_rows k
  obtain ⟨E,o,H,h,empty⟩ := (actual_zero_vector k).returns
  let l : Routine := ⟨D,d⟩
  let r : Routine := ⟨E,o⟩
  have pop (x : AnyBitmap k) : ∃ t W, (if x.rows.isEmpty then r else l).takes x.input x.vector t W ∧
      (x.rows=[] → t≤H*(x.input.length+1)^h ∧ W=t) := by
    by_cases hx:x.rows=[]
    · have flag : x.rows.isEmpty=true := by simp [hx]
      rw [if_pos flag]
      obtain ⟨t,ht,ret⟩ := empty ⟨x,hx⟩
      exact ⟨t,t,ret,fun _=>⟨ht,rfl⟩⟩
    · have flag : ¬x.rows.isEmpty=true := fun yes=>hx (List.isEmpty_iff.mp yes)
      rw [if_neg flag]
      let q : BitmapInput k :=
        ⟨x.slots,x.rows,Nat.pos_of_ne_zero (fun z=>hx (List.length_eq_zero_iff.mp z))⟩
      obtain ⟨t,ht,ret⟩ := run_ q
      exact ⟨t,_,ret,fun e=>(hx e).elim⟩
  choose T W ret using pop
  obtain ⟨S,B,b,route⟩ := marked l r
  obtain ⟨Z,p,A,a,tag⟩ := forward (empty_flag k) S.device S.out
  refine ⟨⟨Z,p⟩,A,a,B,b,H,h,T,W,fun x=>(ret x).2,?_⟩
  intro x
  obtain ⟨u,hu,got⟩ := route x.rows.isEmpty x.input x.vector (T x) (W x) (ret x).1
  obtain ⟨t,ht,done_⟩ := tag x (Fields.word x.vector) u _ got
  exact ⟨t,by omega,done_⟩

end AnyBitmap
#print axioms AnyBitmap.actual_total_bitmap
end ETHSharpOuter.SparseDfs.Flower

