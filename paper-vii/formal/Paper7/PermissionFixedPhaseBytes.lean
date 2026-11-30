import Paper7.PermissionFixedPhaseCloning
import Paper7.AlgebraPermissionExposedSourceOrdinal
import Paper7.AlgebraPermissionExposedOrderedBytes

/-! The numerical row names of the regularly phased formula. For each
literal the phase is its chronological index plus one. Cycles are
listed in increasing original-variable and phase order. -/
namespace Paper7.PermissionFixedPhaseBytes
open DefinitionalCNF CNFCloning PermissionDiagonalOrder PermissionFixedPhaseCloning
open PermissionIndexedFile CircuitEncoding.Code
def row (w:ℕ) (C:Clause ℕ):List Bool:=List.replicate C.length true++[false]++C.flatMap (fun p=>p.2::field w p.1)
def rows_ (w:ℕ) (F:CNF ℕ):=F.flatMap (row w)
def number (F:CNF (Fin n)):=rename Fin.val F
def label (h e:ℕ) (C:Clause ℕ):Clause ℕ:=List.ofFn (fun j:Fin C.length=>
  (C[j].1*(h+1)+e+j.val+1,C[j].2))
def stamp (h:ℕ):ℕ→CNF ℕ→CNF ℕ
  | _,[]=>[]
  | e,C::F=>label h e C::stamp h (e+C.length) F
theorem stamp_len (h e:ℕ) (F:CNF ℕ):(stamp h e F).length=F.length:=by
  induction F generalizing e with | nil=>rfl | cons C F ih=>simp only [stamp,List.length_cons,ih]
theorem stamp_at (h e:ℕ) (F:CNF ℕ) (i:Fin F.length):
    (stamp h e F)[i.val]'(i.isLt.trans_eq (stamp_len ..).symm)=label h (e+total (F.take i.val)) F[i]:=by
  induction F generalizing e with
  | nil=>exact Fin.elim0 i
  | cons C F ih=>
    induction i using Fin.cases with
    | zero=>simp only [stamp,List.getElem_cons_zero,Fin.val_zero,List.take_zero];rfl
    | succ i=>
      change (stamp h (e+C.length) F)[i.val]'_ =label h (e+total (C::F.take i.val)) F[i]
      rw [ih];change label h (e+C.length+total (F.take i.val)) F[i]=label h (e+(C.length+total (F.take i.val))) F[i]
      rw [Nat.add_assoc]
theorem stamp_shift (h e:ℕ) (F G:CNF ℕ):stamp h e (F++G)=stamp h e F++stamp h (e+total F) G:=by
  induction F generalizing e with
  | nil=>rfl
  | cons C F ih=>
    simp only [List.cons_append,stamp,ih];rw [Nat.add_assoc];rfl
theorem numeric_ (F:CNF (Fin n)) (w:ℕ):PermissionIndexedFile.clauses w F=rows_ w (number F):=by
  rw [PermissionExposedInputFile.rows_eq]
  simp only [number,rename,rows_,List.flatMap_map]
  apply List.flatMap_congr;intro C _
  simp only [row,List.length_map,List.flatMap_map,PermissionExposedInputFile.row,PermissionFileAddress.row,PermissionExposedInputFile.lits_eq];rfl
theorem at_copy (F:CNF (Fin n)):
    rename (Fin.val∘spot) (copies F)=stamp (total F) 0 (number F):=by
  apply List.ext_getElem
  · simp only [rename,copies,List.length_map,List.length_ofFn,stamp_len,number]
  · intro i h₁ h₂
    have hi:i<(number F).length:=by rwa [stamp_len] at h₂
    have fit:i<F.length:=by simpa only [number,rename,List.length_map] using hi
    rw [stamp_at _ _ _ ⟨i,hi⟩]
    have mass:total ((number F).take i)=total (F.take i):=by
      simp only [number,rename,←List.map_take,total,List.map_map,Function.comp_def,List.length_map]
    rw [mass,Nat.zero_add]
    simp only [rename,copies,List.getElem_ofFn,List.map_ofFn,number,label,Function.comp_def,Fin.getElem_fin,List.getElem_map,List.length_map]
    apply List.ext_getElem
    · simp
    · intro j hj _
      simp only [List.getElem_ofFn]
      have jlt:j<F[i].length:=by simpa only [List.length_ofFn] using hj
      let u:Position F:=⟨⟨i,fit⟩,⟨j,jlt⟩⟩
      refine Prod.ext ?_ rfl
      change (numbering F u).val+1+(total F+1)*(F[i][j].1).val=_
      rw [PermissionExposedSourceOrdinal.position]
      change total (F.take i)+j+1+(total F+1)*(F[i][j].1).val=(F[i][j].1).val*(total F+1)+total (F.take i)+j+1
      ring
#print axioms stamp_shift
#print axioms at_copy
end Paper7.PermissionFixedPhaseBytes
