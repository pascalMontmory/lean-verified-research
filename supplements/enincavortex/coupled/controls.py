from coupled import Table,study
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    control=Table(0)
    dry=Table(None)
    for k in (0,1):
        print('dry')
        study(control,dry,k,8192,dry=True)
        print('cooled with changed angular flux')
        study(control,control,k,8192,ppm=200)
    print('OK')
