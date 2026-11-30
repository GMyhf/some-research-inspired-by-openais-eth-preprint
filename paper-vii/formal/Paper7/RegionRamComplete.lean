import Paper7.RegionRamProgram
/-! Exact final-file lookup and all-time memory address range. The
initial RAM is blank. Every write outside the declared address interval
preserves its previous bit. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Ram
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.Routines

def Complete (x:Source) (f:x.Values) (m:Tables.Memory):Prop:=
  ∀k:Key x.limit,k.vertex<x.rows.length→k.ports.length=(x.region k.vertex).ports→
    (read m x.limit k.vertex k.ports (NativeIntegerCRT.width (x.region k.vertex).budget+1)).1=x.expected f k

theorem certified (x:Source) (f:x.Values) (m:Tables.Memory) (h:Ready x f m x.total):Complete x f m:=by
  intro k live shape
  let q:Demand.Query:=⟨⟨x,k.vertex,live⟩,k.ports,shape⟩
  have j:Source.number k.ports<x.entries k.vertex:=by
    change _<2^(x.region k.vertex).ports;rw [←shape];exact (Source.recover _).1
  have before:x.offset k.vertex+Source.number k.ports<x.total:=
    (show x.offset k.vertex+Source.number k.ports<x.offset (k.vertex+1) from Nat.add_lt_add_left j _).trans_le (x.strict_offset.monotone live)
  have slot:=lookup x f m x.total h k live shape before
  have size:(x.expected f k).length=NativeIntegerCRT.width (x.region k.vertex).budget+1:=bit_count q f
  rw [←size];exact read_correct _ _ _ _ _ slot

theorem unchanged (m:Tables.Memory) (ks:List Word) (bs a:Word) (different:a∉ks):
    setAll m ks bs a=m a:=by
  induction ks generalizing m bs with
  | nil=>rfl
  | cons k ks ih=>
    cases bs with
    | nil=>rfl
    | cons b bs=>
      have neq:a≠k:=fun eq=>different (List.mem_cons.mpr (Or.inl eq))
      have away:a∉ks:=fun hit=>different (List.mem_cons_of_mem _ hit)
      change setAll (Tables.put m k b) ks bs a=m a
      rw [ih _ bs away];exact Function.update_of_ne neq ..

theorem Visit.outside {z:Program} {C W t:ℕ} {q y a:Word} {m n:Tables.Memory} (s:Visit z C W q y m n t)
    (far:C<2^a.length):n a=m a:=by
  obtain ⟨_,_,_,value,wire,_,_,_,_,_,_,_,_,_,_,limit,rfl,_,_⟩:=s
  exact unchanged m (instructions wire) value a (fun hit=>Nat.not_le_of_gt far (limit a hit))

theorem Loop.outside {z:Program} {C W t:ℕ} {q a:Word} {m n:Tables.Memory} (s:Loop z C W q m n t)
    (far:C<2^a.length):n a=m a:=by
  induction s with
  | stopped=>rfl
  | step act _ ih=>exact ih.trans (act.outside far)

theorem Runs.outside {z:Program} {C W t:ℕ} {q a:Word} {n:Tables.Memory} (s:Runs z q C W n t)
    (far:C<2^a.length):n a=false:=by obtain ⟨_,_,_,_,go,_⟩:=s;exact go.outside far

end Paper7.RegionHierarchy.Deployment.Ram
#print axioms Paper7.RegionHierarchy.Deployment.Ram.certified
#print axioms Paper7.RegionHierarchy.Deployment.Ram.Runs.outside
