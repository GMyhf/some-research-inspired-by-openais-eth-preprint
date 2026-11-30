import Paper7.BackdoorPhysicalLeafRecords
import Paper7.BackdoorPhysicalDenseSource

namespace Paper7.QuadraticVerifier.BackdoorCount.LeafSource.Pins
open Explicit RankReduction RankReduction.Physical NativeBinary CircuitLanguages.Preparation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

def matrix (l:Layout k) (d dest:Term k):Family k:=
  .each l.R (record l.up (last k) d.up (rowStart dest (widthT d)))

theorem matrix_done {l:Layout k} {L:Input n r} {B z:Support n} (s:Seen l v m cap L B z) (d dest:Term k)
    (dim:d.eval v=Bᶜ.card) (high:cap≤dest.eval v) (hz:z⊆B) (small:Low L B):
    let out:=rows 0 m ((matrix l d dest).rows v);let sq:=compactRows L B z;let width:=polyCells Bᶜ.card
    (∀i:Fin r,∀j<width,out (dest.eval v+i.val*width+j:ℕ)=Tape.atCell (entry sq i.val) j) ∧ agree (dest.eval v) out m:=by
  let qs:=compactRows L B z;let width:=polyCells Bᶜ.card
  have count_:qs.length=r:=List.length_ofFn
  have read_ (i:Fin r):entry qs i.val=sampledRow L B z i:=by
    rw [entry,List.getElem?_eq_getElem (i.isLt.trans_eq count_.symm),Option.getD_some]
    change (List.ofFn (fun j=>compactRow B z (L j)))[i.val]=_
    rw [List.getElem_ofFn];exact (canonical B z (L i) hz (small i)).symm
  have result_:=GateQueries.batch l.R _ v m (dest.eval v) width (fun i j=>Tape.atCell (entry qs i) j) (by
    intro i hi old prior;let row:Fin r:=⟨i,hi.trans_eq s.R⟩
    let here:=rowStart dest (widthT d)
    have addr:here.eval (extend v i)=dest.eval v+i*width:=by rw [start_value,width_value,dim]
    have seen:=s.keep (fun j h=>prior j (h.trans_le high))
    have run_:=record_done (seen.up i) (last k) d.up here row (last_value ..) ((Term.lifted ..).trans dim) (by rw [addr];omega)
    have eq:=read_ row;change entry qs i=sampledRow L B z row at eq
    refine ⟨?_,by simpa only [addr] using run_.2⟩
    intro j hj;change _=Tape.atCell (entry qs i) j;rw [eq];simpa only [addr] using run_.1 j hj)
  exact ⟨fun i=>result_.1 i.val (i.isLt.trans_eq s.R.symm),result_.2⟩

theorem matrix_bytes {l:Layout k} {L:Input n r} {B z:Support n} (s:Seen l v m cap L B z) (d dest:Term k)
    (dim:d.eval v=Bᶜ.card) (high:cap≤dest.eval v) (hz:z⊆B) (small:Low L B):
    let qs:=compactRows L B z;let out:=rows 0 m ((matrix l d dest).rows v)
    view out (dest.eval v) (r*polyCells Bᶜ.card)=Physical.raw qs:=by
  let qs:=compactRows L B z;let width:=polyCells Bᶜ.card;let out:=rows 0 m ((matrix l d dest).rows v)
  have cr:qs.length=r:=List.length_ofFn
  have len:(Physical.raw qs).length=r*width:=by
    rw [LeafFile.raw_length,cr]
  have pos:0<width:=by dsimp [width,polyCells];omega
  have cells:=(matrix_done s d dest dim high hz small).1
  change view out (dest.eval v) (r*width)=Physical.raw qs
  rw [view_ofFn];apply List.ext_getElem
  · simp only [List.length_ofFn,len]
  · intro j hj hj';have bound:j<r*width:=hj'.trans_eq len
    let i:Fin r:=⟨j/width,(Nat.div_lt_iff_lt_mul pos).mpr bound⟩
    have h:=cells i (j%width) (Nat.mod_lt _ pos)
    have orig:=original_bit qs i.val (i.isLt.trans_eq cr.symm) (j%width) (Nat.mod_lt _ pos)
    have idx:i.val*width+j%width=j:=Nat.div_add_mod' j width
    change memory (Physical.raw qs) (i.val*width+j%width:ℕ)=_ at orig
    rw [idx] at orig
    have ax:dest.eval v+i.val*width+j%width=dest.eval v+j:=by omega
    rw [ax,←orig] at h
    simpa only [List.getElem_ofFn] using h.trans (memory_at (Physical.raw qs) ⟨j,hj'⟩)

end Paper7.QuadraticVerifier.BackdoorCount.LeafSource.Pins
#print axioms Paper7.QuadraticVerifier.BackdoorCount.LeafSource.Pins.matrix_bytes

