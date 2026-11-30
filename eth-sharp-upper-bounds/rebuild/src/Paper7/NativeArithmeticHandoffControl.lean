import Paper7.NativeArithmeticHandoffMedia

/-! Each moving iteration takes two physical transitions. The first
moves every positive parameter head left and copies the next original
bit when appropriate. The second marks each newly visited unary cell. -/
namespace Paper7.NativeArithmeticFile.Handoff
open WordSimulation WordSimulation.MultiTape Streaming

inductive Mode where | walk | paint (active : Fin 3→Bool) | rewind
def glyph : Mode→Fin 5→Bool
  | .walk=>![false,false,false,false,false]
  | .paint a=>![true,false,a 0,a 1,a 2]
  | .rewind=>![false,true,false,false,false]
def decode (r : Fin 5→Bool) : Mode:=if r 1 then .rewind else if r 0 then .paint ![r 2,r 3,r 4] else .walk
theorem roundtrip (m : Mode) : decode (glyph m)=m:=by
  cases m with
  | walk|rewind=>rfl
  | paint a=>change Mode.paint ![a 0,a 1,a 2]=Mode.paint a;apply congrArg Mode.paint;funext i;fin_cases i <;> rfl

abbrev Probe:=Query 5 5 9→Bool
def reg (v : Probe) (i : Fin 5):=v (.inl i)
def peek (v : Probe) (i : Fin 5) (h : Fin 9):=v (.inr (i,h))
def moving (v : Probe) (i : Fin 3):=!(peek v (slot i) 0)
def stay : Fin 5→Fin 3:=fun _=>1

def advance (v : Probe) (a : Fin 3→Bool) : Action 5 5 9:=
  ⟨glyph (.paint a),group (fun i=>peek v (slot i)) (peek v 3)
    (if a 0 then writeBit (peek v 4) (peek v 3 0) else peek v 4),
    group (fun i=>if a i then 0 else 1) (if a 0 then 2 else 1) (if a 0 then 2 else 1)⟩
def color (v : Probe) (a : Fin 3→Bool) : Action 5 5 9:=
  ⟨glyph .walk,group (fun i=>if a i then writeFlag (peek v (slot i)) else peek v (slot i)) (peek v 3) (peek v 4),stay⟩
def clean (v : Probe) : Action 5 5 9:=
  ⟨glyph .rewind,group (fun i=>strip (peek v (slot i))) (peek v 3) (peek v 4),stay⟩
def back (v : Probe) : Action 5 5 9:=⟨glyph .rewind,peek v,group (fun _=>1) 1 0⟩
def command (v : Probe) : Option (Action 5 5 9):=
  match decode (reg v) with
  | .walk=>if ∃i : Fin 3,moving v i=true then some (advance v (moving v)) else some (clean v)
  | .paint a=>some (color v a)
  | .rewind=>if peek v 4 8 then none else some (back v)
def machine : Machine 5 5 9:=⟨Vector.ofFn (fun i=>command (decodeKey i))⟩
theorem fetched (C : Config 5 5 9) : machine.table[code (read C)]=command (read C):=by
  change (Vector.ofFn _)[(code (read C)).val]=_;rw [Vector.getElem_ofFn,decode_code]
theorem fetch_step (C : Config 5 5 9) (a : Action 5 5 9) (hit : command (read C)=some a) :
    MultiTape.step machine C=applyAction a C:=by
  unfold MultiTape.step result;rw [fetched,hit];rfl

def cfg (md : Mode) (ns heads from_ : Fin 3→ℕ) (mark : Bool) (xs : List Bool) (pos : ℕ) (data : List Bool) (dst : ℕ) : Config 5 5 9:=
  ⟨glyph md,group (fun i=>(heads i:ℤ)) (pos:ℤ) (dst:ℤ),
    group (fun i=>parameter mark (from_ i) (ns i)) (bitTape xs) (matrixTape data)⟩
def remain (ns : Fin 3→ℕ) (j : ℕ) (i : Fin 3):=ns i-j
def live (ns : Fin 3→ℕ) (j : ℕ) (i : Fin 3):=decide (j<ns i)
def payload (fs xs : List Bool) (j : ℕ):=fs++xs.take j
def ready (ns : Fin 3→ℕ) (fs xs : List Bool) (j : ℕ):=cfg .walk ns (remain ns j) (remain ns j) true xs (min j xs.length) (payload fs xs j) (payload fs xs j).length
def pending (ns : Fin 3→ℕ) (fs xs : List Bool) (j : ℕ):=cfg (.paint (live ns j)) ns (remain ns (j+1)) (remain ns j) true xs (min (j+1) xs.length) (payload fs xs (j+1)) (payload fs xs (j+1)).length
def rewinding (ns : Fin 3→ℕ) (fs xs : List Bool) (z : ℕ):=cfg .rewind ns (fun _=>0) (fun _=>0) false xs xs.length (fs++xs) z

theorem selected (C : Config 5 5 9) (i : Fin 5) (h : Fin 9) : peek (read C) i h=C.tape i (C.head i) h:=rfl
theorem control_read (md : Mode) (ns heads from_ : Fin 3→ℕ) (mark : Bool) (xs : List Bool) (pos : ℕ) (data : List Bool) (dst : ℕ) :
    decode (reg (read (cfg md ns heads from_ mark xs pos data dst)))=md:=roundtrip md
theorem scanned (ns : Fin 3→ℕ) (fs xs : List Bool) (j : ℕ) : moving (read (ready ns fs xs j))=live ns j:=by
  funext i
  simp only [moving,selected,ready,cfg,group_param,parameter_origin,live,remain]
  apply Bool.eq_iff_iff.mpr;simp;omega

end Paper7.NativeArithmeticFile.Handoff
#print axioms Paper7.NativeArithmeticFile.Handoff.scanned
