// Generator declarations are shared by the strict and weak recursors.
// The proofs about their Homs belong to the selected presentation.
import {
  catAsTerm, homCat, objGrpd, walkingArrowCat, walkingArrowOne,
  walkingArrowIsOneCat, walkingArrowSeg, walkingArrowZero, walkingBase, walkingEndCat, walkingIsOneCat, walkingLoop,
} from '../../prebuilt/types/builders';
import { isNCatG } from './equiv';
import { E } from '../../prebuilt/types/elab/elab_ast';
import { elabDef } from '../../prebuilt/types/elab/elaborate';
import { ElabEnv } from '../../prebuilt/types/elab/env';

export function installWalkingArrowGenerators(env: ElabEnv): ElabEnv {
  env.withNamespace('WalkingArrow', () => {
    if (!env.tryGetDeclExact('WalkingArrow.Cat')) {
      elabDef(env, {
        name: 'Cat',
        ty: E.strictCat(0),
        body: E.core(catAsTerm(walkingArrowCat)),
      });
    }
    if (!env.tryGetDeclExact('WalkingArrow.zero')) {
      elabDef(env, {
        name: 'zero',
        ty: E.core(objGrpd(walkingArrowCat)),
        body: E.core(walkingArrowZero),
      });
    }
    if (!env.tryGetDeclExact('WalkingArrow.one')) {
      elabDef(env, {
        name: 'one',
        ty: E.core(objGrpd(walkingArrowCat)),
        body: E.core(walkingArrowOne),
      });
    }
    if (!env.tryGetDeclExact('WalkingArrow.isOneCat')) {
      elabDef(env, {
        name: 'isOneCat',
        ty: E.core(isNCatG(1, walkingArrowCat)),
        body: E.core(walkingArrowIsOneCat),
      });
    }
    if (!env.tryGetDeclExact('WalkingArrow.seg')) {
      elabDef(env, {
        name: 'seg',
        ty: E.core(objGrpd(homCat(walkingArrowCat, walkingArrowZero, walkingArrowOne))),
        body: E.core(walkingArrowSeg),
      });
    }
  });
  return env;
}

export function installWalkingEndGenerators(env: ElabEnv): ElabEnv {
  env.withNamespace('WalkingEnd', () => {
    if (!env.tryGetDeclExact('WalkingEnd.Cat')) {
      elabDef(env, {
        name: 'Cat',
        ty: E.strictCat(0),
        body: E.core(catAsTerm(walkingEndCat)),
      });
    }
    if (!env.tryGetDeclExact('WalkingEnd.base')) {
      elabDef(env, {
        name: 'base',
        ty: E.core(objGrpd(walkingEndCat)),
        body: E.core(walkingBase),
      });
    }
    if (!env.tryGetDeclExact('WalkingEnd.isOneCat')) {
      elabDef(env, {
        name: 'isOneCat',
        ty: E.core(isNCatG(1, walkingEndCat)),
        body: E.core(walkingIsOneCat),
      });
    }
    if (!env.tryGetDeclExact('WalkingEnd.loop')) {
      elabDef(env, {
        name: 'loop',
        ty: E.core(objGrpd(homCat(walkingEndCat, walkingBase, walkingBase))),
        body: E.core(walkingLoop),
      });
    }
  });
  return env;
}
