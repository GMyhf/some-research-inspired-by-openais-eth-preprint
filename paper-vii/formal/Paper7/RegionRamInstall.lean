import Paper7.RegionRamRow
/-! One finite dispatcher for all regional D2 phases and the real escape
instruction. The empty escape comes from the selected ordinary routine. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.RamEngine
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Frames

theorem full_table (default_:Routine) (stages:Fin n→Routine):∃m:Table stages,
    ∀(p:Packet n) (out:Word) (t W:ℕ),(stages p.phase).takes p.local out t W→
    let P:=m.A*(p.file.length+1)^m.e;∃u≤P+t,m.routine.takes p.file out u (P+W):=by
  obtain ⟨S,K,k,select⟩:=Routines.tagged default_ stages
  obtain ⟨Z,o,B,b,front⟩:=forward (route n) S.device S.out
  have poly:PolyBound (fun n=>B*(n+1)^b+1+K*(n+1)^k):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=poly
  have all_ (p:Packet n) (out:Word) (t W:ℕ) (act:(stages p.phase).takes p.local out t W):
      let P:=A*(p.file.length+1)^e
      ∃u≤P+t,FileCall.Returns Z o (Fields.word p.file) (Fields.word out) u (P+W):=by
    obtain ⟨s,hs,chosen⟩:=select p.phase p.local out t W act
    obtain ⟨u,hu,go⟩:=front p _ s _ chosen
    have fee:=Nat.mul_le_mul_left K (Nat.pow_le_pow_left (Nat.add_le_add_right (local_length p) 1) k)
    have cost_:=pay p.file.length;dsimp only at cost_
    change s≤K*(p.local.length+1)^k+t at hs
    change u≤B*(p.file.length+1)^b+1+s at hu
    exact ⟨u,by omega,space_mono go (by omega)⟩
  exact ⟨⟨⟨Z,o⟩,A,e,fun p ev=>all_ p ev.code⟩,all_⟩

structure Core (D:Decider) (d:Fin D.k) where
  op:Routine
  start:ℕ
  load:ℕ
  H:ℕ
  h:ℕ
  escape:∀q:Word,let P:=H*(q.length+1)^h;∃t≤P,op.takes (enter load q) [] t P
  row_:∀p:RamFrames.Port,∃A e K:ℕ,RowStage p op start load D d A e K

theorem installed (D:Decider) (d:Fin D.k):Nonempty (Core D d):=by
  let root:=BatchFrames.client (0:Fin 4);let site:=BatchFrames.client (1:Fin 4)
  let act:=BatchFrames.client (2:Fin 4);let load:=BatchFrames.client (3:Fin 4);let body:=BatchFrames.slot 4 0
  obtain ⟨entry⟩:=Dynamic.root_site body
  obtain ⟨ground⟩:=GroundFrames.site_request act
  obtain ⟨dr⟩:=GroundFrames.driver D d load act
  have parked:Computes (id:Word→Word) (fun _=>[]):=(constant (id:Word→Word) []).computes
  obtain ⟨Q,q,B,b,flag⟩:=parked
  let idle:Routine:=⟨Q,q⟩
  let tail:Fin 4→Routine:=![entry.routine,ground.routine,dr.routine,idle]
  obtain ⟨ops,sel,⟨engine⟩⟩:=BatchFrames.install tail (1:Fin 4)
  let grounded:GroundFrames.GroundCode ops load site act D d:=⟨ground,sel 1,dr,sel 2⟩
  obtain ⟨m,all_⟩:=full_table dr.routine ops
  have poly:PolyBound (fun n=>m.A*(load.val+n+3)^m.e+B*(n+2)^b):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨H,h,pay⟩:=poly
  refine ⟨⟨m.routine,root,load,H,h,?_,fun port=>row port m root load body site act entry (sel 0) engine grounded⟩⟩
  intro x
  let packet:Packet _:=⟨load,false,x,[]⟩
  obtain ⟨t,ht,empty_⟩:=flag (false::x)
  have selected:ops load=idle:=sel 3
  have base:(ops load).takes packet.local [] t (B*(x.length+2)^b):=by rw [selected];exact empty_
  obtain ⟨u,hu,used⟩:=all_ packet [] t _ base
  have sz:packet.file.length+1=load.val+x.length+3:=by
    simp only [packet,Packet.file,Packet.body,save,Bool.false_eq_true,if_false,List.length_cons,List.length_append,
      ResidueSegments.unary_length];omega
  have cap:m.A*(load.val+x.length+3)^m.e+B*(x.length+2)^b≤H*(x.length+1)^h:=pay x.length
  change u≤m.A*(packet.file.length+1)^m.e+t at hu;rw [sz] at hu
  change t≤B*(x.length+2)^b at ht
  have area:m.A*(packet.file.length+1)^m.e+B*(x.length+2)^b≤H*(x.length+1)^h:=sz ▸ cap
  exact ⟨u,by omega,space_mono used area⟩

end Paper7.RegionHierarchy.Deployment.Demand.RamEngine
#print axioms Paper7.RegionHierarchy.Deployment.Demand.RamEngine.installed
