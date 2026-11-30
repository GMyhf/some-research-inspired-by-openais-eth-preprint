import Paper7.NativeValuePublicSweep

/-! Filtering the measured physical candidate scan produces exactly
the original retained point list, with the original order, point
values, and concatenation of all signed Hermite row records. -/
noncomputable section
namespace Paper7.NativeValueOracle.PublicSweep
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History NativeDfsSchedule NativePhysicalSlots
open NativeDfsOrigin.Table
def tick (i:Ix):List i.1.z.points:=if kept i then [pick i] else []
theorem ticket_number (i:Ix) (hi:kept i=true):Point.Menu.number (pick i)=i.2:=by
  apply Fin.ext;change (pick i).val.val=i.2.val;rw [choose_eq,if_pos hi]
theorem projected (b:Level) (xs:List (Fin (N b))):
    (xs.flatMap (fun i=>tick ⟨b,i⟩)).map (Point.Menu.number (a:=b.s.a) (u:=b.z.u))=xs.filter (Point.Menu.keep b.s.a b.z.u):=by
  induction xs with
  | nil=>rfl
  | cons i xs ih=>
    rw [List.flatMap_cons,List.map_append,ih,List.filter_cons]
    change (tick ⟨b,i⟩).map (Point.Menu.number (a:=b.s.a) (u:=b.z.u))++_=(if kept ⟨b,i⟩ then i::_ else _)
    by_cases h:kept ⟨b,i⟩=true
    · rw [tick,if_pos h,if_pos h,List.map_singleton,ticket_number _ h,List.singleton_append]
    · rw [tick,if_neg h,if_neg h,List.map_nil,List.nil_append]

theorem numbers (b:Level):b.z.order.map (Point.Menu.number (a:=b.s.a) (u:=b.z.u))=Point.Menu.listed b.s.a b.z.u:=by
  let xs:=Point.Menu.listed b.s.a b.z.u
  have eqn (j:Fin xs.length):Point.Menu.number (Point.Menu.order b.s.a b.z.u j)=xs.get j:=Fin.ext (Point.Menu.val_slot _)
  rw [NativeDfsActive.Parent.order,List.map_ofFn]
  exact (congrArg List.ofFn (funext eqn)).trans (List.ofFn_get xs)

theorem same_order (b:Level):(List.finRange (N b)).flatMap (fun i=>tick ⟨b,i⟩)=b.z.order:=by
  have inj:Function.Injective (Point.Menu.number (a:=b.s.a) (u:=b.z.u)):=by
    intro x y same_;apply Subtype.ext
    rw [←Point.Menu.number_slot x,←Point.Menu.number_slot y,same_]
  exact (List.map_injective_iff.mpr inj) ((projected b (List.finRange (N b))).trans (numbers b).symm)

def records (i:Ix):Files.Word:=if kept i then recordFile (i.1.mesh.entries i.1.values (pick i)) else []
theorem stream (b:Level):(List.finRange (N b)).flatMap (fun i=>records ⟨b,i⟩)=recordFile b.rs:=by
  let rows:=fun t:b.z.points=>recordFile (b.mesh.entries b.values t)
  have block_ (i:Fin (N b)):records ⟨b,i⟩=(tick ⟨b,i⟩).flatMap rows:=by
    unfold records tick;by_cases h:kept ⟨b,i⟩=true
    · rw [if_pos h,if_pos h,List.flatMap_singleton]
    · rw [if_neg h,if_neg h,List.flatMap_nil]
  calc
    _=(List.finRange (N b)).flatMap (fun i=>(tick ⟨b,i⟩).flatMap rows):=List.flatMap_congr (fun i _=>block_ i)
    _=b.z.order.flatMap rows:=by rw [←List.flatMap_assoc,same_order]
    _=recordFile b.rs:=by
      have cat:=PointRecords.flatten_records (b.z.order.map (b.mesh.entries b.values))
      simp only [←List.flatMap_def,List.flatMap_map] at cat
      exact cat.symm

end Paper7.NativeValueOracle.PublicSweep
#print axioms Paper7.NativeValueOracle.PublicSweep.same_order
#print axioms Paper7.NativeValueOracle.PublicSweep.stream
