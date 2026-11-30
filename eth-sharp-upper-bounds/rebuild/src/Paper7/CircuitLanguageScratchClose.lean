import Paper7.CircuitLanguageScratchFiles
import Paper7.CircuitLanguageScratchRight

/-! Finish the reusable map on the actual blank after its last input
record and return the exported binary stream to head position zero.
Both physical output tracks are identified at every signed address. -/
namespace Paper7.CircuitLanguages.Preparation.Scratch.Map
open FiniteControl WordSimulation.MultiTape Relativized Relativized.Counter ReductionLanguages

theorem finish (D : Decider) (out : Fin D.k) (o : Fin D.k→ℤ) (r : Fin D.q→Bool) (q text : Word) :
    let s:=fresh (files q text q.length) o r
    let z:=framed (externalAt q text q.length 0) (blank o) (fun _ _ _=>false) stop r
    travel D out s z (text.length+2) ∧ (device D out).stopped (placed (layout D.k) z) := by
  let B:=blank o
  let marks : Marks D.k:=fun _ _ _=>false
  let start:=files q text q.length
  let v:=scanned (joined start B marks)
  have miss : v src 1=false := raw_blank q
  have f : command D out initial r v=some (event rewind r v (external 1 0) idle noneMarks) := by
    change (if v src 1 then _ else _)=_;rw [miss];rfl
  have enter:=moved D out start B marks initial rewind r r _ idle _ f
  have keep : update B.head marks noneMarks=marks := kept _ _
  rw [still,keep,show change start (external 1 0)=externalAt q text q.length ((text.length:ℤ)-1) by
    dsimp only [start,files];rw [ex_move];simp [displacement];rfl] at enter
  let frame (p : Pc) (j : ℤ):=framed (externalAt q text q.length j) B marks p r
  have run_ (t : ℕ) (lim : t≤text.length) : travel D out (frame rewind (text.length-1)) (frame rewind (text.length-1-t)) t := by
    induction t with
    | zero=>simp only [Nat.cast_zero,sub_zero];rfl
    | succ t ih=>
      let j:ℤ:=text.length-1-t
      let ex:=externalAt q text q.length j
      let read_:=scanned (joined ex B marks)
      have index : 0≤j ∧ j<text.length := by dsimp [j];omega
      have hit : read_ dst 1=true := by
        change outTape text.reverse j 1=true
        rw [output_cells]
        obtain ⟨h,eq⟩:=Int.eq_ofNat_of_zero_le index.1
        rw [eq];exact (at_cell (Fields.word text) h (by change h<text.length;omega)).2
      have step_ : command D out rewind r read_=some (event rewind r read_ (external 1 0) idle noneMarks) := by
        change (if read_ dst 1 then _ else _)=_;rw [hit];rfl
      have one:=moved D out ex B marks rewind rewind r r _ idle _ step_
      rw [still,keep,show change ex (external 1 0)=externalAt q text q.length (j-1) by
        dsimp only [ex];rw [ex_move];simp [displacement];rfl] at one
      have path:=join (ih (by omega)) one
      simpa only [frame,j,Nat.cast_succ,sub_sub] using path
  have middle:=run_ text.length le_rfl
  rw [show (text.length:ℤ)-1-text.length= -1 by omega] at middle
  let ex:=externalAt q text q.length (-1)
  let read_:=scanned (joined ex B marks)
  have left_ : read_ dst 1=false := left_blank text.reverse (-1) (by decide) 1
  have f' : command D out rewind r read_=some (event stop r read_ (external 1 2) idle noneMarks) := by
    change (if read_ dst 1 then _ else _)=_;rw [left_];rfl
  have last:=moved D out ex B marks rewind stop r r _ idle _ f'
  rw [still,keep,show change ex (external 1 2)=externalAt q text q.length 0 by dsimp only [ex];rw [ex_move];simp [displacement]] at last
  have path:=join enter (join middle last)
  refine ⟨?_,?_⟩
  · simpa only [show 1+(text.length+1)=text.length+2 by omega] using path
  · exact (FiniteControl.stopped (layout D.k) (command D out) _).mpr rfl

theorem layout_zero (j : TapeId k) : (layout k j).val=0 ↔ j=src := by
  have e : (layout k src).val=0 := rfl
  exact ⟨fun h=>(layout k).injective (Fin.ext (h.trans e.symm)),fun h=>h ▸ e⟩

theorem original (D : Decider) (out : Fin D.k) (q : Word) :
    (device D out).initial (Fields.word q)=placed (layout D.k) (fresh (files q [] 0) (fun _=>0) D.control) := by
  apply config_ext
  · rfl
  · funext i;obtain ⟨i,rfl⟩:=(layout D.k).surjective i
    rw [show (placed (layout D.k) (fresh (files q [] 0) (fun _=>0) D.control)).head (layout D.k i)=
      (joined (files q [] 0) (blank (fun _=>0)) (fun _ _ _=>false)).head i by simp [placed,fresh,framed]]
    rcases i with i|i
    · fin_cases i <;>rfl
    · rcases i with i|i <;>rfl
  · funext i z b;obtain ⟨i,rfl⟩:=(layout D.k).surjective i
    rw [source_cells]
    change (if _ then _ else _)=((joined (files q [] 0) (blank (fun _=>0)) (fun _ _ _=>false)).tape ((layout D.k).symm (layout D.k i)) z b)
    rw [Equiv.symm_apply_apply]
    rcases i with i|i
    · fin_cases i
      · change (if (layout D.k src).val=0 then _ else _)=_;rw [if_pos (show (layout D.k src).val=0 from rfl)];rfl
      · rw [if_neg (fun h=>by have f:=(layout_zero _).mp h;cases f)];rfl
    · rw [if_neg (fun h=>by have f:=(layout_zero _).mp h;cases f)]
      rcases i with i|i <;>rfl

end Paper7.CircuitLanguages.Preparation.Scratch.Map
#print axioms Paper7.CircuitLanguages.Preparation.Scratch.Map.finish
