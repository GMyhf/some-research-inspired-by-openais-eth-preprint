import GeometryCallbackBank
import NeutralSuffix
import PackedOccurrenceOrdinals

/-! Fully executable physical incidence bank from actual packed occurrence
record bytes and two unary dimensions. No pre-prepared ordinal/dictionary. -/
namespace SharpETH.Fixed.Producer
noncomputable section
open Paper7 NativeDfsControl.Files CircuitEncoding.Code
local instance : BEq Word := instBEqOfDecidableEq

structure PreparedGeometry where
  data : OccurrenceRecords
  L : Nat
  n : Nat
  pos : 0<n
  ownersFit : ∀ j : Fin data.records.length, (data.records.get j).1<L

def PreparedGeometry.source (a : PreparedGeometry) :=
  pair a.data.file (pair (tally a.L) (tally a.n))

def PreparedGeometry.R (a : PreparedGeometry) := a.data.keys.dedup.length

def PreparedGeometry.oldRow (a : PreparedGeometry) (j : Nat) : Word :=
  if h : j<a.data.records.length then
    let item := a.data.records.get ⟨j,h⟩
    let rank := a.data.keys.dedup.idxOf item.2
    field (a.L+a.n).size item.1 ++ (field (a.R+a.n).size rank ++ [false,false])
  else []

def PreparedGeometry.neutral (a : PreparedGeometry) : NeutralShape := ⟨a.L,a.R,a.n,a.pos⟩

def PreparedGeometry.target (a : PreparedGeometry) :=
  NativeDfsBatch.collected a.oldRow a.data.records.length ++
    NativeDfsBatch.collected a.neutral.row a.n

private theorem tally_append {I : Type} {src : I → Word} {x y : I → Nat}
    (a : Computes src (fun i=>tally (x i))) (b : Computes src (fun i=>tally (y i))) :
    Computes src (fun i=>tally (x i+y i)) :=
  (a.append b).congr (fun i=>by rw [tally,tally,tally,List.replicate_add])

theorem physical_prepared_geometry :
    Computes PreparedGeometry.source PreparedGeometry.target := by
  let src := PreparedGeometry.source
  let p := copy src
  have r := p.first.computes.then_ (dictionary_from_packed.reindex PreparedGeometry.data)
  have rN := r.then_ (count_framed_records.reindex (fun a : PreparedGeometry=>a.data.keys.dedup))
  have lN := p.second.first.computes
  have nN := p.second.second.computes
  have headN : Computes src (fun a=>tally a.data.records.length) := by
    apply (p.first.computes.then_
      (count_framed_records.reindex (fun a : PreparedGeometry=>a.data.records.map OccurrenceRecords.pack))).congr
    intro a
    rw [Function.comp_apply,List.length_map]
  let I := Σ a : PreparedGeometry, Fin a.data.records.length
  let qsrc : I → Word := fun z=>pair (src z.1) (tally z.2.val)
  let q := copy qsrc
  let f : I → OccurrenceAddress := fun z=>⟨z.1.data,z.2⟩
  have request := (q.first.first.both q.second).computes
  have l := request.then_ (left_owner_from_packed.reindex f)
  have rr := request.then_ (right_ordinal_from_packed.reindex f)
  have lv := q.first.computes.then_ ((tally_append lN nN).reindex (fun z : I=>z.1))
  have rv := q.first.computes.then_ ((tally_append rN nN).reindex (fun z : I=>z.1))
  have cb : Computes qsrc (fun z=>z.1.oldRow z.2.val) := by
    let left : I → Nat := fun z=>(z.1.data.records.get z.2).1
    let right : I → Nat := fun z=>z.1.data.keys.dedup.idxOf (z.1.data.records.get z.2).2
    have hx (z : I) : left z < z.1.L+z.1.n :=
      (z.1.ownersFit z.2).trans_le (Nat.le_add_right ..)
    have hy (z : I) : right z < z.1.R+z.1.n := by
      apply lt_of_lt_of_le _ (Nat.le_add_right ..)
      apply List.idxOf_lt_length_iff.mpr
      apply List.mem_dedup.mpr
      exact List.mem_map.mpr ⟨_,List.get_mem ..,rfl⟩
    apply (endpoint_words qsrc _ _ left right hx hy lv rv l rr).congr
    rintro ⟨a,⟨j,h⟩⟩
    rw [PreparedGeometry.oldRow,dif_pos h]
  let loop := collect_rows src (fun a=>a.data.records.length) PreparedGeometry.oldRow
    (fun a=>a.data.pos) cb
  have old := (p.computes.both headN).then_ loop
  have suffix := (lN.both (rN.both nN)).then_ (native_neutral_suffix.reindex PreparedGeometry.neutral)
  exact old.append suffix

#print axioms physical_prepared_geometry
end
end SharpETH.Fixed.Producer
